# An entry-point contract for the incremental kernel

## Goals

Goal 1, fast building and checking, and goal 5, the formal theory of Lean. The kernel's proof should cover the entry points the leap stack calls: a long-lived `parse::Input` that is declared into, flushed, checkpointed, rolled back and queried, and that loads and writes module sections and snapshots. After every returned call, including a refusal, a rollback and a publication, it should be stated what the caller can conclude. Each surviving fresh safe declaration should have a derivation at its predecessor. Each imported declaration should carry the evidence on which its acceptance depends.

## Sketch

The abstract state is a base, an ordered list of retained installation blocks, a provisional suffix of candidates, a stack of frame marks and a working module view. `declare` appends to the suffix, a successful `flush` promotes the whole suffix, `checkpoint` saves a mark and `rollback` returns to it. Queries, limits and errors leave the retained list unchanged. The theorem is an invariant over arbitrary call sequences: the safe part of the retained list denotes a well-formed environment in which every fresh declaration was checked against exactly the declarations before it, relative to named premises for what this process did not check. Parallel checking fits by giving each job a view cut off at its own predecessor, and each inductive or quotient package a private overlay for its formation stages. The reference semantics is a sequential checker with a fresh store per job, and a pooled store must justify every hit in the view that uses it. Results of other processes are justified by induction over the actual writers of the exact bytes loaded, and a provenance tag is data. Consistency is a separate corollary with explicit model premises.

## Builds on

Paths are at leap `822a3794bb`. Short Rust paths are relative to `kernel/src/`. `Value/` is relative to `kernel/verification/metalean/Metalean/Checker/`, and `Metalean/` to `kernel/verification/metalean/`. `Spec/` denotes `kernel/verification/aeneas/lean/Proof/Spec/` at `163810d336` on `origin/kernel-proof`. The declaration and cache contracts are in `ideas/kernel-contract.md`, the inductive and model boundaries in `ideas/nested-inductive-metatheory.md`, `ideas/nested-inductive-consistency.md` and `ideas/calculus-boundary.md`, and the proof architecture in `kernel/verification/README.md`.

## Open questions

- Prove which positive cache certificates transport between prefix views and which observations require an exact view. Measure pooled versus fresh stores on both export and incremental workloads before choosing a reuse policy.
- Relate typed handles and generated members to the translated source, including a checked opaque body's type before erasure. `Value/CheckSound.lean:461-478,542-591`
- Transport a writer's heads, rules and accelerator evidence along a dependency embedding into a differently ordered receiver. Prove flat-snapshot reconstruction separately for each image format and its immutable backing.
- Relate the returned query syntax to the opened body under its actual local definitions, using context and substitution representations. `parse/query.rs:14-83`, `check.rs:255-290`, `Value/Soundness.lean:9018-9049`
- Construct the model of the actual initial base and extend it across the supported history. The private `PUnit` seed and `ClassicalEnv.E` are distinct starting environments. The nested case needs the model-extension results specified in `ideas/nested-inductive-consistency.md`. `Value/RawSound.lean:48-50,100-118`, `Value/CheckSound.lean:4365-4382,4622-4644`

## State and invariant

Give each local placement a fresh introduction event and each member a row within it. On replay, also record its origin in the exact source section or image. Two receiver placements can share a writer origin. Rust's `DeclarationIdentity` gives a native module/row or a local identity for a live declaration. It supplies neither an installation epoch nor a source certificate. `parse.rs:179-193`, `parse/views.rs:499-516,753-782`

```lean
namespace Leap.EntryPoints
open Metalean Metalean.Checker.Value

structure BlockId where
  inputId : Nat
  eventId : Nat
abbrev DeclId := BlockId × Nat

inductive Origin where
  | submitted (source : FrozenSubmission)
  | replayed (writer : ProducerRef) (writerBlock : Nat) (embedding : RowMap)

structure InstalledBlock where
  id : BlockId
  origin : Origin
  context : SubmissionView
  rows : List InstalledRow

structure History where
  seed : BaseImage                 -- fresh PUnit seed or an identified loaded base
  blocks : List InstalledBlock

structure Candidate where
  block : InstalledBlock           -- proposed rows, including generated members
  predecessor : PrefixKey          -- seed and ordered predecessor block identities
  method : CheckMethod             -- queued ordinary, staged package, structural flagged

structure Frame where
  token : Nat × Nat
  historyMark : Nat
  registryMark : Nat
  viewMark : ViewMark

structure State where
  inputId : Nat
  nextEvent : Nat
  nextToken : Nat
  history : History
  pending : List Candidate
  bases : List ArtifactRecord
  view : ModuleView
  stack : List Frame
  failed : Bool
  inClique : Bool
end Leap.EntryPoints
```

`FrozenSubmission` is the decoded syntax of a typed-API submission with declaration references fixed to occurrences, including types, values, ordered universe binders, flags, hints and supplied block structure. `InstalledRow` records the actual structural key, display name, declared syntax, kind, generated rules and identity data. `ModuleView` records name registration, imports, current ownership (including `base_owner` updates), mask, installed copies and scratch reservations. `SubmissionView` freezes source routing and effective lookup at entry, including which fixed spellings still select their installed, visible exact keys. `ViewMark` saves the journalled part. `ProducerRef` identifies an actual writer or an explicit external root for the acquired bytes. `ArtifactRecord` binds the exact bytes, module plan, provenance and receiver rows. These are specification types. `Settled s` means no pending suffix, failure or incomplete clique. Snapshot publication additionally requires an empty frame stack. `parse/views.rs:28-81,195-225,383-405,521-595`, `artifact/mod.rs:28-64`, `parse.rs:307-310`

`Realizes G h raw E` witnesses the fold of the mixed installation catalogue and its safe translation to `raw : RawState` and `E : Env ζ`. The fresh seed denotes `punitEnv`, whose private head has no public row. A loaded seed identifies its bytes and bindings and supplies only the semantic evidence specified for that base. At each fresh safe block require the source-matched typing and generated rules in its predecessor and permitted stage. Retain theorem/opaque body evidence before erasure. A flagged block reserves its fresh structural keys without extending the safe environment. Replay transports the corresponding writer rows along the recorded injective, binding-preserving embedding, or uses a stated external premise for those rows. Coverage runs both ways between actual safe public rows and their bindings, including quotient wrappers sharing a logical position. The fold preserves `EnvWF E`, `KEnv.Denotes raw.kE E`, `KEnvAdmissible raw.kE E` and `raw.ka.Valid E`. `Value/Raw.lean:54-60,83-102,1139-1170`, `Value/RawSound.lean:48-50,100-118,579-647`

`Inv G s` requires agreement of the retained rows, view and registry and conditional realization of the current history and every saved history under that history’s own roots. Oldest-to-newest frame marks are nondecreasing prefixes, possibly equal even to the current length. Tokens belong to this input and identify the active top frame on close. Placement and token serials are never rewound. On a ready input `Rep` additionally matches the physical catalogue to history plus pending. Each ready-state candidate `i` records exactly the seed and block IDs of `history.blocks` followed by the first `i` pending blocks, and the view at its own submission. Later unsafe insertions and view changes cannot change that predecessor. For ordinary definitions enqueue checks the value’s universe scope, while for theorem and opaque values it defers that check. A mask identifies underlying imported partial definitions, even while their effective rows are unsafe axioms. A failed state retains the last settled history and frame witnesses. Its physical suffix may be incomplete. `parse.rs:1184-1243`, `parse/views.rs:195-225`, `parse/transaction.rs:444-493,527-556`

Rollback to the matching top mark restores the retained history, registry, journalled view and pre-mark syntax denotations. It discards pending work, clears failure and clique state, clears scratch reservations and reselects registered copies. If unrelated module B reserves `b := declaration_name(x)` for A’s hidden `x` before a nested checkpoint and never installs `b`, rolling back that checkpoint preserves the syntax handle `b` but can make `visible_constant(x)` return `x` again. The generation can advance. `parse/transaction.rs:527-556`, `parse/views.rs:87-103,121-152,230-249,605-637`

## Transitions

A transition records the call, its return, embedded barriers and any publication. The sequential contract permits extra refusals on checking paths. A refused operation can still have settled an earlier submission at its opening barrier. The table gives the target logical effects and cites the corresponding Rust paths.

| Call group | Transition and failure effect | Implementation |
| :--- | :--- | :--- |
| `Input::new`, builders, inspections, memory release | `new` starts a fresh epoch. Interning extends syntax. `get_decl` reads the physical row, `declared` checks routed physical presence and visibility, `count` returns a submission counter, and `visible_constant` can return an absent key. `declaration_name` can reserve an uninstalled key. Memory release preserves installed declarations. | `parse.rs:311-402,1924-1939`, `parse/views.rs:605-674` |
| `declare` | Requires a ready input. A duplicate acknowledges existing row(s), possibly pending. A fresh ordinary job, inline package with generated rows, or structurally admitted flagged block enters the ordered suffix at its submission view. Typed unsafe inductives take the package path. The proposed private stage overlay exposes provisional rows to construction while reserving acceptance for settlement. Errors may leave dirty physical rows. | `declaration.rs:223-325`, `parse.rs:1021-1029,1154-1273`, `inductive.rs:455-540`, `quotient.rs:16-93` |
| `flush` | On a ready input, join submitted checks, run remaining jobs and require a complete clique. The target promotes the whole suffix in submission order if all succeed. Failure retains the previous accepted history and sets `failed`. | `parse.rs:1837-1879,1944-1968`, `parse/transaction.rs:444-455` |
| `checkpoint`, `commit_checkpoint`, `rollback` | `checkpoint` flushes before opening a frame. Exclusive-map failure can follow successful settlement with `failed = false`. Commit checks top-token ownership, flushes and pops the frame, restoring masked partial definitions on module close. Rollback checks ownership even after failure, joins workers ignoring verdicts, restores the frame marks and clears pending work and failure. A wrong token leaves the input untouched. Rollback takes its token by value. | `parse/transaction.rs:8-18,143-168,444-563`, `env.rs:142-182`, `parse/views.rs:105-152` |
| Module views (`name_native_module`, `base_modules`, `base_owner`, `enter_module`) | Register module names, base DAG, base ownership, or enter an active view inside a checkpoint. Direct `enter_module` does not flush `pending`, updating `view` directly. `select` resolves visible copies for source names by `subsumes` or rejects with `AlreadyDeclared`. A successful route to a copy makes the corresponding fixed spelling unavailable to implicit recognition. Derivability in the safe visible rows alone requires caller-supplied base ownership to preserve their closure under bound dependencies and whole package entries at each selected view; `base_owner` can hide the type of an otherwise visible row. | `parse/views.rs:231-285,428-463,483-595` |
| Native artifacts (`begin_`, `commit_`, `rollback_`, `import_module_artifact`) | `begin` resolves imports, opens publication and module frames and enters the view/mask. `commit` closes the inner frame, encodes and registers the section with the supplied provenance, then commits publication. An inner flush or encode error rolls back publication. Explicit rollback closes inner then outer. Import checks the digest, direct imports and header before opening frames, then checks sparse references, decodes/replays and commits or rolls back. | `artifact/mod.rs:162-309,455-488`, `artifact/io.rs:17-40`, `artifact/manifest.rs:58-122`, `artifact/decls.rs:695-741` |
| Snapshots (`create`, `write`, `load`, `load_mapped`, `write_bootstrap`, `load_bootstrap_mapped`) | `create` reads a trusted export and writes its ABI-qualified base. Both writers serialize physical tables after `ensure_quiescent`. Bootstrap also checks the requested module layout. Loads create a fresh input epoch from the flat image, restoring a section registry only for bootstrap. | `snapshot.rs:34-41,76-103,139-253`, `parse/trusted.rs:12-55`, `artifact/io/bootstrap.rs:13-40,91-123` |
| Queries (`whnf_under`, `infer_under`, `is_def_eq_under`), `with_limits` | A query flushes first. Flush failure propagates. After a successful flush the query body borrows the environment with a fresh store, opens the supplied operands using locals from operand zero, returns the updated term arena to the input and preserves the flushed history even on query error. `with_limits` scopes the limits captured by ordinary declaration jobs. | `parse/query.rs:14-83`, `limits.rs:29-36,50-75`, `parse.rs:1231-1238` |

## Theorem and proof sketch

`Exec r₀ events r` records normally returned calls, arguments, results and external products. `Steps G` includes embedded flushes, token failures, input replacement and publication. A flat-image rename may precede an error during pruning. `RefinesTrace` matches actual results and products to abstract events, decoding handles in their live epochs. A query step requires its result judgment under the roots and local context at the query. `Origins` relates placements and acknowledgements to those events. `Rep` permits a dirty physical suffix after failure. Acquired rows have an operational reading even before their typing premises are discharged. `ExternalOK G (RootsOf G o)` supplies the assumed bindings and validity of each external root supporting observation `o`. An acquisition without a certified writer for the observed bytes is an explicit root. Compute a product’s support at publication, even if its writer later rolls back. Each finite prefix is itself a run. `snapshot.rs:92-103,119-132`

```lean
section
open Metalean Metalean.Checker.Value Leap.EntryPoints

-- Each predicate below is a design interface.
def HistorySound (G : ProducerGraph) (h : History) : Prop :=
  ExternalOK G (RootsOf G (.history h)) →
    ∃ (raw : RawState) (ζ : Sigs) (E : Env ζ), Realizes G h raw E

def OutputSound (G : ProducerGraph) (t : List StepEvent) : Prop :=
  ∀ p ∈ publishedOutputs t, ExternalOK G (RootsOf G (.output p)) → PublishedSound G p

theorem abstract_trace_sound {G : ProducerGraph} {s₀ s : State} {t : List StepEvent}
    (h₀ : Inv G s₀) (run : Steps G s₀ t s) :
    Inv G s ∧ Origins G s₀ t s ∧ HistorySound G s.history ∧ OutputSound G t

theorem rust_entry_points_sound {G : ProducerGraph} {r₀ r : RustInput} {s₀ : State}
    {events : List RustEvent} (init : InitialRep G r₀ s₀)
    (run : Exec r₀ events r) (live : LiveArguments r₀ events) :
    ∃ (t : List StepEvent) (s : State), RefinesTrace events t ∧ Steps G s₀ t s ∧
      Rep r s ∧ Inv G s ∧ Origins G s₀ t s ∧ HistorySound G s.history ∧
      (Settled s → TwoWayRowMatch r s) ∧ OutputSound G t

theorem consistency_corollary {G : ProducerGraph} {h : History} {raw : RawState}
    {ζ₀ ζ : Sigs} {E₀ : Env ζ₀} {E : Env ζ} (real : Realizes G h raw E)
    (pre : Env.Prefix E₀ E) (base : RealizedSeedExtension h E₀ E pre)
    (m₀ : Env.Model E₀) (ax : AxiomWitnessesAlong pre m₀)
    (supp : Env.Prefix.ForallEnv (fun P d => d.SetSupported P) pre) : E.Con
end
```

**Open:** For every finite prefix of normally returned calls from a represented fresh or loaded input with live arguments, there is a matching abstract run, including actual returns and emissions. Its retained history and each open frame denote a well-formed, admissible safe environment with valid accelerators under that history’s own external premises. At settlement the physical rows match the effective mixed catalogue in both directions. Each surviving fresh safe member has its source-matched derivation at its predecessor and stage. Each imported member has its transported evidence or its explicitly assumed binding. A duplicate points to the original occurrence, and a safe axiom contributes formation of its type. `PublishedSound` relates the exact emitted bytes to the realized writer rows and bindings they encode, under the product’s own roots even across later rollback. `InitialRep` establishes `Inv` at entry. `LiveArguments` requires live handles and structurally valid decoded storage, including immutable mapped backing. The Rust target concerns the implementation with the entry-point changes below.

Induct on the returned effects. Apply an opening flush before saving a frame or taking a subsequent error, and select the saved conditional witness on rollback. At settlement, induct on the ordered suffix. **Open:** show each successful Rust check with a realized predecessor gives the corresponding sequential admission for the same translated syntax and sufficient fuel. Where the adapter uses `stepRawDecl`, apply `stepRawDecl_sound`. Internal `checkDecl_sound` gives a matching entry and prefix extension. Carry accelerator validity and use the theorem-body result or strengthen the opaque-body interface using `checkConstDecl_sound`. Replay uses producer induction and a relocation lemma. For consistency, `RealizedSeedExtension` identifies the actual base and extension, including imports. `AxiomWitnessesAlong` supplies a valid interpretation at each axiom step in the model constructed up to that step. Apply `addAxiom` there and `Env.Model.extend` on axiom-free supported segments, then `con_wf` to the resulting model and `EnvWF E`. `E.Con` negates the assertion that every well-formed closed type has a closed inhabitant. A statement about the public `False` also needs its binding and empty interpretation or elimination rule. **Open:** discharge these model premises for the deployed base and any nested extension outside the supported fragment. `Value/RawSound.lean:637-647,960-1007`, `Value/CheckSound.lean:461-478,542-591,4354-4399,4622-4644`, `Metalean/SetSemantics/Consistency/Extension.lean:49-88`, `Metalean/SetSemantics/Consistency/Main.lean:23-50`, `Metalean/SetSemantics/Consistency/Environment.lean:194-200`, `Metalean/Typing/Env/Defs.lean:94-102`, `Metalean/SetSemantics/Soundness.lean:256-264`

## Parallel checks and packages

Rust inserts safe ordinary candidates before typing. `submit` freezes terms and shares one checking snapshot among workers. Large batches can be reordered and workers can steal work and reuse stores. On an all-success join, `finish` checks a success bit for every original job. On certain reordered failure paths it rechecks unverified earlier jobs for diagnostics. The bits establish coverage once each bit has a sound interpretation. `parse.rs:1223-1243,1837-1923,1959-2085,2221-2264,2322-2368`, `env.rs:205-270`

The syntactic dependency scan alone cannot justify checking a job in the full batch environment. `Known::new` consults the display index for interned names, native authorization can look up unpaired group members by name, an unfolded-value cache hit precedes the flag check, and the native cache stores negative as well as positive decisions. Prove that declaration and metadata accesses reached through submitted syntax or an earlier certified row identify the same structural occurrence in the captured predecessor. For independent recognition, a fixed spelling supplies its installed, visible exact structural key only if the captured route selects that key. A route to a copy gives absence. Otherwise a copied `Nat` defined to be a proposition could give a numeral that proposition as its type. Check package and operation permissions on the resulting bindings. A module with only copies of the standard support cannot use them for numeral or string admission, the native arithmetic shortcuts, special `And` expansion, the reserved `propext` signature or primitive quotient formation. The literal refusal is stricter than stock Lean, which types a numeral at the constant named `Nat` in its environment and a string at `String`. `lean4 v4.35.0:src/kernel/type_checker.cpp:315–320,src/Lean/Expr.lean:621–627` Direct source occurrences use the submission routing. Existing bodies keep their bound structural keys. Thus two different rows displayed as `x` can be used in one check, for instance through a previously installed body and a newly translated argument. Each exact key must continue to denote its own row. `parse.rs:1591-1642`, `env.rs:207-269,300-342`, `nbe.rs:751-770,3146-3161,3240-3247`, `native.rs:364-423`, `parse/views.rs:189-193,251-285,428-441,605-610,741-749`, `elab/src/kernel.rs:175-189`

The reference is a sequential prefix checker with a fresh store per job. Each binding or absence used as semantic evidence for job `i` must hold in its reference predecessor; a pooled shortcut may use a different search path when its typed postcondition holds there. Each pooled-store hit must justify the same use in that view, safety mode, local/universe context and live arenas, including transport in either direction between an eligible exact spelling and its absence. **Open:** transport positive certificates whose premises remain valid across an append-only extension under fixed routing, mask and stage. A positive result may itself depend on absence or contain a cached stuck subresult. A maximum-read stamp suffices for backward reuse only after proving it bounds the complete dependencies and that no absence-sensitive premise changes. Keep negative native verdicts, `STUCK` and other absence-sensitive results local to their exact context unless separately justified. `Store::unfolded` caches values. `nbe.rs:3056-3089,3146-3161,3240-3247`

Keep inline submission and error order. A flush before a fresh package could report an earlier ill-typed ordinary definition before the malformed package that currently fails first, and would introduce a batch barrier. Inline validation takes the parser’s submission prefix conditional on settlement of earlier groups; its private formation stages expose only the members and operations permitted for formers, constructors, recursors and nested restoration. For each independently named prerequisite of a quotient component, require the visible exact key selected by the stage view. Follow the Eq constructor through the selected family. The private result enters the working catalogue immediately and the complete block enters accepted history only at ordered settlement. **Open:** implement exact-original-or-absent lookup for parser-side package checks in their permitted formation stage, establish stage validity for their cache hits, and match their generated heads, equations and provisional diagnostics stage by stage. `declaration.rs:223-245,279-291`, `inductive.rs:509-539,756-771,925-987`, `quotient.rs:39-93`, `error.rs:304-313`

## The safe fragment and axioms

The safe projection omits flagged rows and their computation rules and reindexes safe bindings by retained placement. A partial-axiom mask changes the working presentation of a flagged row. A successful fresh safe check must yield a valid derivation in the safe projection. The presence of a flagged name can still prevent a fresh declaration with that name in the mixed catalogue. `declaration.rs:223-245`, `declaration/identical.rs:368-379,434-440`, `parse/views.rs:195-225`

Ordinary fresh unsafe/partial declarations and flagged mutual definitions undergo structural checks without ordinary typing jobs. In the partial scanner the unsafe test applies to `Const`, while a `Proj` owner is checked for existence and visibility. Safe constant use rejects both flags. On a cache miss `definition` checks the flags before unfolding, and `absent_arguments` declines the optimization for flagged definitions. Typed unsafe inductives generate flagged recursors. Trusted unsafe export packages install flagged axioms retaining former/constructor identity metadata. Import revalidates partial blocks under an active mask. **Open:** justify safe erasure for every reduction, implicit dependency, projection and cache path. `parse.rs:1167-1222,1245-1273,1471-1516`, `nbe.rs:3146-3161,3972-3982,5112-5124`, `inductive.rs:515-539,1537-1555`, `parse/trusted.rs:185-232`, `artifact/decls.rs:702-717`

Safe derivability permits a well-formed axiom `h : False`. The consistency corollary covers initial, imported and recovery axioms via the same model as the retained declarations. `KEnvAdmissible` also has a nested branch and does not imply `SetSupported` at every extension. `Value/CheckSound.lean:4365-4382`, `Metalean/SetSemantics/Consistency/Extension.lean:49-68`

## Evidence crossing process boundaries

For each observation, use a finite acyclic graph of actual producer events. A leaf is a proved fresh seed or an explicitly assumed external base with a faithful reading. A writer node identifies an actual healthy publication, its bytes, its dependencies and the semantics under which it checked or acquired the rows. For `snapshot::create` include the trusted export as a root and require its ordinary rows’ bound dependencies to exist in their certified source predecessors; `trusted_entry` inserts them without the ordinary dependency walk. Matching exact bytes avoids a collision premise for that comparison. When only a digest names an object, require an anchored expected digest and binding to that object. Require compatible producer and reader semantics in either case. A caller-selected `Provenance` tag records an assertion about production. If every leaf is a proved seed, writer induction needs no external typing premise. `snapshot.rs:74-103`, `artifact/io.rs:17-40`, `artifact/mod.rs:215-255`

| Boundary | What the kernel checks | What remains unchecked | How the theorem states it |
| :--- | :--- | :--- | :--- |
| Native module section | Digest, toolchain, module name and ordered direct imports, sparse references in the import closure, table bounds, fresh destination keys, fixed-name relocation restrictions, block order, closedness, universe arity/scope, row kind/flags, family links, literal support and partial-block rechecks under a mask. `artifact/io.rs:17-40`, `artifact/mod.rs:271-309,455-488`, `artifact/manifest.rs:58-122`, `artifact/arena.rs:405-425,535-553`, `artifact/decls.rs:309-374,385-416,560-595,695-741,762-801` | Ordinary rows are inserted without typing. The reader does not prove positivity or quotient typing. | **Open:** embed the writer’s actual dependency closure in the receiver and transport rows, equations and implicit bindings, or assume the exact external rows. |
| Flat snapshot and bootstrap image | Export loads check length/mtime, header, ABI/hash scheme, alignment, section directory and table capacities. Bootstrap also checks the supplied ordered section identities, toolchain and registry/ownership. `flat.rs:72-85,121-212`, `snapshot.rs:139-253`, `artifact/io/bootstrap.rs:91-163` | `create` uses trusted ordinary rows. Loaders skip typing, and packed decode may fail later. Flat exports rebuild with fresh module/view state. `parse/trusted.rs:58-106,130-169,185-232`, `snapshot.rs:238-253,406-444` | **Open:** prove reconstruction of the serialized projection for a healthy writer, or assume a faithfully represented base. Mapped backing must stay immutable. |
| Stand-in and command recovery | The driver rolls back the failed module, submits the stock-derived declarations in a new module and publishes with `StandIn`. Worker recovery may separately check an axiom at the submitted type or a `sorryAx`-based type. `elab/src/build/driver.rs:599-618,1387-1414,1483-1499`, `elab/src/kernel/worker.rs:1393-1455` | Success can include replacements or an absent name. The import wrapper drops the provenance return. `elab/src/kernel/worker.rs:891-921,1605-1615` | Certify the actual surviving submissions and interpret any retained recovery axioms for consistency. |
| Identical typed redeclaration | Compares the existing signature and kind-specific fields. Mutual definitions compare memberwise. Theorem identity uses structural body comparison when a body is stored, otherwise a 128-bit proof fingerprint. `declaration/identical.rs:100-113,133-145,353-440,445-469,496-549` | A fingerprint match adds no row and supplies no typing derivation for the new proof. The original can be pending or externally acquired. `declaration.rs:223-245`, `parse.rs:3128-3144` | A fresh success follows its admission path. An acknowledgement refers to the existing occurrence and its original evidence if settled. The installed-state theorem needs no fingerprint collision assumption. |

## Queries, limits and errors

All three queries flush, borrow the whole environment with a fresh store and return the updated term arena to the input. A failed query body can follow successful settlement. Only its post-flush effect preserves history. The first operand supplies the local domains and let values. The API does not establish module visibility or check the local telescope on entry. For full inference assume scoped live syntax, valid universe parameters and a represented well-formed safe context. For `infer_under` the target is `Γ ⊢ e : T`, with `T` the opened result. For WHNF, `Γ ⊢ e : T` entails `Γ ⊢ e ≡ w : T` for the opened result `w`. For a true conversion result on operands typed at `T`, require `Γ ⊢ a ≡ b : T`. These judgments use the first operand’s let definitions after reopening any returned λs or Πs. A `false` conversion result supplies no proof of inequivalence. **Open:** relate opening, inference, reduction and readback to these judgments. `parse/query.rs:14-83`, `check.rs:255-290,360-384,438-443`, `Value/Soundness.lean:8993-9049`

Ordinary jobs capture declaring limits. The builtin precheck and synchronous package validators use other paths. `Limits::check` runs the job and returns its result unless a heartbeat observed exhaustion or cancellation, in which case it returns the latched resource error. **Open:** erase successful heartbeat tests while preserving the check’s derivation and valid cache uses. One-way soundness requires no identical retry outcome under different limits or scheduling. `limits.rs:29-36,50-103`, `parse.rs:1231-1238,2356-2368`, `check.rs:14-44`, `declaration.rs:279-291`

Worker diagnostics copy reachable syntax into owned storage and import their term handles into the returning input. A wrong token errors before flushing. A checkpoint can settle the preceding batch and then fail to open. A module commit can instead roll back already settled inner work after a plan, typing or encoding error. Declaration and flush errors poison the input and may leave provisional rows. `error.rs:240-298,301-313,347-380`, `parse.rs:1921-1923,1944-1947`, `parse/transaction.rs:143-168,444-463,483-501`, `artifact/mod.rs:222-242`

## What Ok means per entry point

These postconditions concern normally returned calls with live input-owned handles. A settled branch can be retracted by an outer rollback. Certification is conditional on refinement and the roots of the observation.

| Public kernel entry point | What a successful return entitles the caller to conclude | Implementation |
| :--- | :--- | :--- |
| `Input::new` | Fresh settled input with empty public history, empty frames, and fresh `inputId`. | `parse.rs:311-345` |
| `declare` | Fresh ordinary work queued, a fresh package conditionally validated, a flagged block admitted under its own rules, or existing occurrence(s) acknowledged. A duplicate never certifies a new proof body. | `declaration.rs:223-325`, `parse.rs:1161-1243`, `declaration/identical.rs:399-412,445-469` |
| `flush` | Current suffix settled with `¬inClique`. All safe candidates in the suffix are certified in submission order over their predecessors. | `parse.rs:1867-1879,1944-1964` |
| `checkpoint` | Embedded `flush` succeeded and the returned token owns a new innermost frame marking this settled state. | `parse/transaction.rs:460-493` |
| `commit_checkpoint` | Matching innermost frame settled and closed into its parent. Closing a module restores masked partial definitions. | `parse/transaction.rs:498-519` |
| `rollback` | Closes the matching frame, discards post-mark installations, clears failure and preserves pre-mark syntax handles. Uninstalled mint reservations are cleared and active routes are selected again from installed copies. | `parse/transaction.rs:527-557`, `parse/views.rs:121-152,230-249` |
| `name_native_module` | Unique native module name/index recorded outside any active checkpoint (current code omits `transaction_ready`). | `parse/views.rs:483-497` |
| `base_modules`, `base_owner` | Base module DAG or base ownership metadata recorded for future visibility (current code omits `transaction_ready`). | `parse/views.rs:521-557` |
| `enter_module` | Module view and `subsumes` routing activated inside an open checkpoint. The current call skips a flush and omits `transaction_ready`. | `parse/views.rs:562-595` |
| `declaration_name` | Returns the structural key for this display name in the active view, possibly minting an uninstalled copy route. | `parse/views.rs:615-638` |
| `visible_constant`, `declared`, `display_name`, `repeated`, `view_generation`, `declaration_identity` | Respectively, the routed key or fallback, visible physical presence, the display counterpart (which can intern syntax), copy/route presence, current routing generation, and an optional live module/row identity. None certifies a row. | `parse/views.rs:499-516,605-674` |
| `fingerprint_of` | Returns a structural 128-bit fingerprint using declaration identities for referenced names. It supplies no closedness, typing or injectivity judgment. | `declaration/identical.rs:105-119,133-145` |
| `begin_module_artifact` | Direct imports matched installed hashes/toolchain, the embedded checkpoints settled prior work, and the module view/mask is active. | `artifact/mod.rs:104-124,148-198` |
| `commit_module_artifact` | Inner `module` flushed and committed, section bytes/digest emitted for the module delta, registered in `bases`, and `publication` committed. Caller-supplied `Provenance` is recorded as data, and the returned section outlives a later ancestor rollback. | `artifact/io.rs:23-30`, `artifact/mod.rs:215-269` |
| `rollback_module_artifact` | Inner `module` then outer `publication` rolled back without producing a section. | `artifact/mod.rs:202-205` |
| `import_module_artifact` | Replayed the supplied bytes and installed the module. Returns the encoded provenance tag. A semantic claim needs the stated writer or base evidence. | `artifact/io.rs:33-40`, `artifact/mod.rs:271-309,455-488`, `artifact/decls.rs:695-741` |
| `snapshot::path`, `snapshot::create` | `path` computes the ABI-qualified name. `create` builds the flat base using trusted export ingestion. | `snapshot.rs:34-41,74-87`, `parse/trusted.rs:12-55,73-106` |
| `snapshot::write`, `snapshot::write_bootstrap` | Serialized physical tables and, for bootstrap, the requested registry. Both writers require a quiescent input (see change 1 for the failure flag). Bootstrap also requires matching layout and complete ownership. | `snapshot.rs:92-104,165-177`, `parse.rs:307-310`, `artifact/io/bootstrap.rs:13-40`, `parse/views/bootstrap.rs:34-47` |
| `snapshot::load`, `load_mapped`, `load_bootstrap_mapped` | Fresh input from an image passing the loader's layout checks and, for bootstrap, its registry checks. Row typing needs writer or external evidence. The mapped forms require immutable backing. | `flat.rs:72-85,121-212`, `snapshot.rs:135-157,179-191,238-253`, `artifact/io/bootstrap.rs:91-123` |
| `whnf_under`, `infer_under`, `is_def_eq_under` | The embedded flush settled prior work. From that boundary the query preserves accepted history and returns a reclosed reduct, reclosed inferred type, or conversion boolean under the conditions above. | `parse/query.rs:14-83`, `check.rs:255-290` |
| `with_limits` | Returns the closure's result and restores the prior thread-local declaring limits. A successful `Limits::check` observed no latched heartbeat or cancellation error. | `limits.rs:29-36,58-75,87-103` |
| `release_checking_memory`, `take_large_checking_release` | Drops pooled stores and trims decoded pages when `jobs` and `pending` are empty, or reads and clears the oversized-release flag. Both preserve accepted history. | `parse.rs:1924-1939` |
| `get_decl`, `count`, syntax/index helpers, `Error` accessors | `get_decl` returns a physical row and `count` reports submitted groups. Builders and index helpers return syntax or decoded fields. Error accessors return diagnostics, including provisional signatures. | `parse.rs:287-300,348-454`, `error.rs:301-313,358-362` |

The elaborator adds the following observable boundaries.

| Elaborator barrier | What changes for the caller | Implementation |
| :--- | :--- | :--- |
| `Kernel::check`, `Kernel::check_finished`, `Kernel::block` | `check` translates and commits the batch, `check_finished` also flushes explicitly, and `block` commits the closure's actual submissions on success. An enclosing frame may still retract them. | `elab/src/kernel.rs:262-291,915-937,991-1013` |
| `Kernel::inductive`, `BuildKernel::inductive` | The first reads generated recursors after checking the translated block. The background worker wrapper also records a retractable layer. | `elab/src/kernel.rs:1030-1077`, `elab/src/kernel/worker.rs:652-676,1295-1300` |
| `BuildKernel::finish`, `BuildKernel::check` | Completes outstanding background work. Refusals and replacement choices are recorded separately for retrieval, so unit success alone does not certify all the originals. | `elab/src/kernel/worker.rs:275-283,453-468,891-921,1250-1256,1393-1455` |
| `BuildKernel::check_tentative`, `BuildKernel::retract`, `BuildKernel::probe_declarations` | In the background implementation a nonempty tentative batch installs a retractable layer. Retraction by name removes the first matching layer and all later layers. A probe rolls back its temporary transaction. | `elab/src/kernel/worker.rs:286-369,1329-1353,1517-1552` |
| `BuildKernel::commit_module`, `BuildKernel::rollback_module`, `BuildKernel::import_section`, `BuildKernel::load_bootstrap_image` | Returns section bytes/hash, discards an active module, replays a mapped section while dropping its provenance return, or replaces the worker input and translation state with a loaded kernel. | `elab/src/kernel/worker.rs:548-636,1236-1248,1554-1615` |
| `BuildKernel::fork` | Finishes outstanding work and forks the worker process. Independent post-fork epochs require a storage/process refinement. | `elab/src/kernel/worker.rs:250-263,1156-1165,1191-1205,1301-1304` |

## Lean kernel and Rust refinement

The proposed Lean adapter models occurrence resolution, sequential prefix settlement, package stages, safe projection, frame marks, module visibility, duplicate outcomes, query observations, permitted refusals and external evidence. Its proof reuses the value checker at the points where the adapter actually calls it.

**Open:** Rust refinement must connect live handles, arenas, undo journals, pages, forks and rollback to the state model. It must prove worker coverage and view-scoped cache validity, codec and storage correspondence, resource/error framing and, for caller-level judgments, elaborator translation and memo rollback. The mathematical kernel need not execute a thread scheduler or a wire codec.

## Changes to the Rust entry points

1. Require an unfailed input as well as top-level quiescence in both snapshot writers. At the pinned commit `ensure_quiescent` tests queued jobs, pending workers, an open transaction and an open clique, and not the failure flag: a closed `bad : Prop := Prop` can be queued and then refused by a root flush, the worker lists are drained while the row remains, and with successful I/O the flat writer serializes it and `load` reconstructs it in a fresh input. An image from such a writer is no evidence of a checked writer. `main` has the flag in the guard since `f32ee560db`. Bootstrap also requires complete registered ownership, which this fresh unowned row lacks. Native module commit requires its own live token and an inner settlement. Keep working lookups for construction and diagnostics. `parse.rs:307-310,1231-1243,1837-1879,1944-1968`, `parse/transaction.rs:343-361,444-455`, `snapshot.rs:92-104,165-191,238-253`, `parse/views/bootstrap.rs:34-47`, `artifact/mod.rs:172-198,222-255`
2. Bind each native shortcut to one coherent mapping from pinned reference members to actual structural rows in the job’s predecessor. Check the operation, operand families, result family and constructors against that mapping, including unpaired group members. Cache the authorization with those identities and synthesize the certified result constructor, or use ordinary reduction if the mapping fails. The operation root requires exact structural name equality. Its dependencies may match modulo copies, yet Boolean arithmetic returns a constructor from the independent global `Known` lookup. For an exact `Nat.beq` package matched with a copied Bool result family, with the original `Bool.true` still installed, the successful shortcut on equal numerals returns a constructor of the original family. This conditional reduct violates preservation of the declared result type. The branches alone do not establish a complete reachable submission trace or an accepted theorem of `False`. Artifact encoding and decoding already reject fixed-name relocation. Checking that restriction only at minting would not establish coherence for existing, loaded or implicitly selected rows. `native.rs:197-199,229-246,364-441`, `nbe.rs:751-770,938-942,2949-2972,3233-3281`, `parse/views.rs:615-637,691-701`, `artifact/decls.rs:64-69,323-351,365-374`, `builtins.rs:54-76`, `nat_reference/v4.35.0.ndjson:892-895,914,1267-1268,1416,1545`
3. Check all required String/Nat support rows for safety in the literal view and check the projection owner’s flags in safe mode. The String schema requires ten bindings but explicitly tests the flags of seven. Fresh reserved Nat declarations also pass a separate builtin check. `projection_type` checks the scrutinee head and structure shape. **Open:** show the typed shortcut and all cache hits preserve the safe projection. `nbe/string_schema.rs:13-35,108-146`, `builtins.rs:68-85,163-175`, `nbe.rs:4147-4170`
4. Apply the partial scanner’s unsafe-use test to a `Proj` owner as it already does to a `Const`. Today a structurally closed partial body can name a visible unsafe owner there, including when partial blocks are rechecked under a mask. This path does not type-check the projection. `parse.rs:1471-1516`, `parse/views.rs:741-749`, `artifact/decls.rs:702-717`
5. Apply the failed-input guard to registry and visibility mutations and to explicit memory release, giving these administrative calls a uniform post-failure contract. Releasing stores on drained workers itself preserves accepted history. `parse/views.rs:483-496,521-594`, `parse.rs:1927-1947`
6. Bind the entered module identity, toolchain, resolved imports and partial-axiom mask in `ModuleCheckpoint` and consume that plan at commit. The current commit rechecks the name/index and direct import indices, but does not compare the entry mask. With zero direct imports its import check cannot constrain the resupplied toolchain. `artifact/mod.rs:28-55,104-124,148-158,182-198,215-269`, `artifact/io.rs:23-30`
7. Capture the strict predecessor and effective routing/mask at enqueue. Establish structural row and metadata access by dependency closure. For independent support require the visible, installed exact key selected by the captured view, record absence for a copy route, and enforce cache transport at every hit, including retry. Retain inline package validation with private stage permissions and stage-valid stores; exclusive parser state with proved isolation can implement the overlay. Publish complete blocks at ordered settlement. **Open:** prove correspondence with the serial checker and with the generated diagnostics.
8. Present masked partial definitions through an immutable view overlay. Raw observers, duplicate checks, partial scanners and checking caches must all see the effective row appropriate to their operation. `parse/views.rs:195-225,579-604`, `env.rs:459-462`, `declaration/identical.rs:368-398`
9. Expose a fresh versus existing result from `Input::declare` and keep theorem fingerprints. Fresh ordinary submission still requires settlement. Preserve the evidence reference alongside the provenance metadata when a caller needs a certified import. `declaration.rs:223-245`, `declaration/identical.rs:399-412`, `elab/src/kernel/worker.rs:1605-1615`
10. Consume an ordinary checkpoint token on successful commit and return it with the error on failure. Keep the active-owner check so a wrong token cannot close another frame. `parse/transaction.rs:483-501,521-529`

## Statements to take from the paused proof

- `Spec/TypedEntry.lean:21-82,144-211,919-930` specifies surviving calls, structured runs, terminal settlement and exact accepted-history coverage. Reuse the save/restore equations. Extend the run to returned errors, embedded barriers, initial images, clique state and surviving external outputs. The old `TypedAccepts` excludes surviving native imports.
- `Spec/TypedEntry.lean:260-335,444-476,594-617` and `Spec/History.lean:18-79,104-139,417-457` distinguish fresh, identical, generated, and relocated origins, track erased source bodies, count dependencies across projections/literals/rules, and separate flagged entries from unapproved-axiom dependence.
- `Spec/TypedArtifactReplay.lean:236-285,385-406,868-906` specifies receiver relocation and carries the actual writer call, bytes, digest and execution. Retain these as obligations of the new codec proof.
- `Spec/TypedQueryEffects.lean:157-199` factors WHNF and conversion through a flush and a terms-only post-flush effect under an engine contract. Extend the statement to `infer_under` and the let-context result.
- `Spec/Public.lean:31-52,146-204` proves `status_zero_iff`, states the `LineConsumerLength` obligation, and connects installed axiom coverage to submitted sources. The semantic conclusion assumes `SemanticCore`. Reuse the coverage discipline with metalean judgments. The Rust-to-kernel and storage refinements remain **Open**. `kernel/verification/PROOF-STATUS.md:7-10,57-76`

## Where the README and code differ

- `kernel/README.md:34-36` describes heap-copy `snapshot::load`. There are also mapped export and bootstrap loaders. The elaborator maps export bases and the worker writes and maps bootstrap images. `snapshot.rs:139-191`, `elab/src/kernel.rs:886-911`, `elab/src/kernel/worker.rs:1581-1603`
- `kernel/README.md:32` states trusted unsafe inductive packages retain "no inductive or constructor metadata". `parse/trusted.rs:185-199,205-225` installs them as unsafe `Kind::Axiom` entries while retaining `Identity::Inductive` and `Identity::Constructor` metadata for redeclaration checks (still with no computational constructors or iota rules).
- `kernel/README.md:46,65-69` shows direct field access to `input.env` and `input.t`. Those fields are `pub(crate)` (`parse.rs:223-225`) and external callers use the public builders at `parse.rs:382-402`.
- `kernel/README.md:77` describes retained theorem bodies. The typed path retains a 128-bit structural fingerprint as declaration identity, while the job still takes the actual value for checking. The native writer rejects a retained theorem-body identity. `declaration.rs:265-269`, `parse.rs:1149-1153,1209-1216,1231-1238`, `declaration/identical.rs:105-113,133-145`, `artifact/decls.rs:205-217`
- `kernel/README.md:54` describes operations blocked once a transaction has failed. A query-body error after successful flush leaves the input ready, and an exclusive-map error can follow successful settlement during checkpoint opening. `parse/query.rs:14-50`, `parse/transaction.rs:143-168,444-463`
