# Module views and section artifacts

This is the module and artifact restriction of the [kernel end statement](kernel-end-statement.md), §§1–4. A module publication returns a byte string to its caller. An import consumes the byte string in its argument. Both are kernel boundaries even when the caller uses no filesystem. Rust references are to `kernel/src` at `3cedaf4a3f`. The [session interface](session-interface.md) supplies cells, syntax readings, public roles, ledger and package judgments. Use the actual graph at the certified build for changed checkpoint and checker sites. The [inductive interface](inductive-interface.md) supplies local admission at a generated block.

## Alphabet and observations

Extend the session alphabet with fresh root creation, the module registry, ownership, ordinary and root view entry, routing and inspection, and the four public artifact operations. The view operations are `name_native_module`, `base_modules`, `base_owner`, `declaration_identity`, `enter_module`, `enter_root_view`, `visible_constant`, `declaration_name`, `declared`, `display_name`, `repeated` and `view_generation` (parse/views.rs). Lift session inspections, checking-memory release, the three queries, typed submission and all three checkpoint operations into a view. Keep the receiver ID, original arguments, observation of the returned value or error, and token ownership from the public ABI. Import from caller-supplied bytes is in scope on either kind of input. Image I/O, mapped loads, freeze/thaw and the NDJSON reader enter with their own alphabets. The initial states for this restriction are the empty host, then any number of fresh input allocations. The image extension can also supply the physical and semantic acquisition conclusions at a loaded input.

Use the section cases of the predicate below. `ModuleCall` is the union above. `observations`, `Plans`, `RootAssignment`, `RootPremises`, `PhysicalAt`, `WorldFamily` and `FamilyOK` are the §4.1–4.2 objects restricted to this alphabet. This transcription extends the inductives in E/Calls and E/Journal. Their versions at `835d327e5a` omit artifact returns, products, acquisitions and the imported-history constructor.

```lean
def ModuleReturns (b : BuildIdentity) : Prop :=
  ∀ p : RustPrefix, (∀ ev ∈ p, ModuleCall ev.call) → ExecPinned b p → Live p →
    (∀ o ∈ observations p, PhysicalAt p o) ∧
    ∀ (J : Selection p) (plans : Plans p J)
      (roots : RootAssignment (unionLeaves J plans)),
      RootPremises (unionLeaves J plans) roots →
        ∃ D : WorldFamily p J plans roots, FamilyOK D
```

Projecting the module alphabet back to session calls gives empty plans and the session returns proposition. The concrete host interpretation, build inventory and returning witnesses remain the extraction/host milestone’s inputs to the final conjunction. `ExecPinned` contains the calls actually executed. Physical conclusions precede root hypotheses even on an input that has successfully imported arbitrary, as yet uninterpreted bytes.

The history of a live input has constructors for fresh allocation, settled submission, and successful import onto a predecessor. Retain the import event and the *entire* directory in the last constructor. Record it even for an empty section. A selected writer cut is a projection of the retained history onto the transitive closure of its ordered direct section dependencies and the ordered local blocks. On commit, the return event identifies the section and the registry update; the producer cut comes from the actual successful inner close. An explicit rollback, a compound error and a successful outer rollback can remove its registry entry. All prior product observations and caller-held bytes continue to refer to their original events.

## Section identities and placements

Use separate addresses for references into a section and for the content addresses stored by the codec. In the following types `Digest` is the 32-byte value of the ABI. A section identity consists of its logical module name, checking/toolchain identity and digest. An acquisition or publication also has an event coordinate. Two imports of the same bytes produce separate placements.

```lean
inductive TableKind | name | level | term | decl
structure SectionId where
  moduleName : String
  toolchain : Digest
  digest : Digest
structure RowAddress where
  sectionId : SectionId
  table : TableKind
  index : Nat
structure WireRow where
  slot : UInt32
  index : UInt32
structure BlockMember where
  digest : Digest
  member : UInt32
structure Manifest where
  toolchain : Digest
  tag : Provenance
  name : String
  direct : List (String × Digest)
  sparse : List (String × Digest)
```

Resolve a wire row at table `t` as follows. Slot `u32::MAX` selects row `index` of the section’s table `t`. Any other slot selects the entry of the ordered sparse list at that slot, then row `index` of that dependency’s table `t`. Both selections are partial. Resolve dependencies through the installed registry, checked toolchain and digest. Compute the full source address set recursively from the direct lists. The sparse list can mention a transitive dependency, and can omit a direct dependency with no explicit encoded operand. Deduplicate identical qualified dependency addresses when paths meet. The injective placement in §4.1 applies to declaration occurrences. Different name, level or term records can intern to the same arena slot; for those pools the required equation is a decoded cell or tree equality.

A directory member has a section-local declaration index (flattened block/member order), block ordinal, group tag, submitted display name, optional earlier parent in this block, universe arity and the stored block-address/member pair. Add the actual receiver key chosen by replay only in the placement relation. The key can differ between receivers. A directory digest is data read from the section. The writer computes it from domain-separated block bytes. The reader copies it. In particular lookup of a dependency occurrence is by the installed section and row number, even when two directory entries carry equal content addresses. At an originating local declaration keep both its canonical public role ordinal and its position in `register_installed`; the two orderings are connected by lookup of the installed key and group role.

## Pure reading at a captured view

Extend a session read scope with its captured current module and closure, owner map on physical keys, scratch and installed routes, effective partial mask and permitted package stage. A binding of an explicit handle uses its decoded structural key at that capture. Retrieve the row at that key and apply stage permission and source visibility. For an older transported expression first use its introducing scope, then map its occurrence. For a fixed spelling also require that its exact key is selected by the route (the default route is identity). A copied declaration has a physical key and a display key. A scratch route with no installed row can change spelling support while adding no coordinate. Retain one common coordinate map and inductive decorations per logical world. Model masked partial definitions by the effective flagged physical row and the binding to the original flagged occurrence.

For each completed or staged capture the refinement gives the structural keys, extant rows and route/visibility equations. The theory instantiates the public table by the two graph equivalences of §2.1, then applies the session’s coordinate filter for the checker. A lookup or query of an existing row must keep its historical occurrence, including on an error path with a pending prefix. For quotient members of a root, record the physical key of each routed prerequisite in the originating scope (`quotient::prerequisite`). Use the resulting quotient head and its own Eq head on later primitive admissions. Global uniqueness of the text `Quot` from the empty-view session invariant cannot identify a copied primitive. A rooted import uses `replay_declaration_name` with protection disabled; subsequent root-local declarations use `declaration_name` with protection enabled.

## Evidence at the theory/refinement boundary

The following data belong to a physical prefix and are constructed before choosing any semantic assignment.

| Object | Fields and equality at the boundary |
| --- | --- |
| Captured view | Input epoch, cut and stage, name-key decoder, effective and underlying rows, module ordinals and ordered parents, closures, owner and optional native row, name routes and mints, capture-time synthetic resolutions, arena cells and scope for each submitted signature/body. |
| Registered section | Entry identity and ordered direct list, provenance, all four installed row tables including level parameter bits, ordered display/physical declaration pairs, per-member content addresses and originating import or publication event. The lookup domain is the actual table length. |
| Writer evidence | Originating event, module marks, retained settlement, flattened registered blocks in producing order, original captured submissions (including erased values), machine checks on their bound dependencies, exact section bytes and returned hash, independent decoded section, row-for-row comparison to encoder inputs at commit, and the new installed registry lookup. |
| Receiver evidence | Actual import argument bytes and hash, bounded manifest cut, actual sparse resolution, complete table and directory parse, fresh reserved receiver keys, constructor or recursor parent links, decoded declarations with their installation equations, count/registry updates, exact final suffix of the reader, and two mark closes. |
| Selection evidence | A writer node points to a qualifying earlier publication of these exact bytes with matching checking identity and dependency coordinates. A leaf denotes the actual outside acquisition when there is no such writer. Retain every node chosen for a shared acquisition across the selection. |
| Source judgments | For a selected writer take the theory’s typed projection at that writer cut; for an external leaf unfold the signed source conditions of `ExternalBytesEq`, `CatalogueAndLedgerAtRoot` and the agreement on shared dependencies. Source syntax is in product-qualified coordinates. Receiver typing and exact placement are conclusions. |

For a complete physical evidence object `e`, construct the candidate placement on each source declaration address: local addresses map through the returned directory; dependency addresses map through their installed section’s receiver registry record. Induction on the installation event supplies the stored map for each dependency. Repeated direct edges give the same physical entry. For different local addresses, directory freshness gives different receiver keys. A fresh key is disjoint from all existing dependency placements. For old addresses, apply the prior registry/address invariant on the union of the dependency closures, including overlaps. A successful import appends one occurrence per installed row, keyed by receiver epoch, import event and member ordinal. The semantic theorem proves `exactPlacement` for *every* selected source node, with this single physical map. The receiver’s seed and ledger prefix survive. In particular an unsafe or partial row has a fresh occurrence but contributes zero logical entries.

The semantic construction needs all source-side judgments it will transport, including the written/positional field exchange and the support-restricted projection clauses for decorated inductives. For a writer, preserve their introduction evidence in the projection. For a leaf the source predicate must imply them under its actual quantifiers. Identifying that implication is part of the proof of the external-leaf case. Supplying them as fresh hypotheses of `ModuleReturns` would change the target.

The section-only proof is indexed by the selected cuts. A writer selection may omit an unrelated outside acquisition from the same physical input, leaving no world assigned to it. Construct the selected dependency slice directly from source receipts and their pre-erasure bound support. The local writer induction quantifies over the worlds assigned to its selected predecessors and embeds into a full writer world **if one is separately selected**. The unrestricted full input has a physical history independently of this choice.

## Decoding section v2

The byte order is little-endian. Use a total prefix parser, with failure for truncated input and for unrecognized tags. Keep the undecoded suffix in its result. The following primitive fixes how a byte field consumes input; all integer and tagged fields below are compositions of it.

```lean
abbrev WireBytes := List UInt8
abbrev Field (α : Type) := WireBytes → Option (α × WireBytes)

def takeBytes (n : Nat) : Field WireBytes := fun xs =>
  if n ≤ xs.length then some (xs.take n, xs.drop n) else none

def reads (f : Field α) (input : WireBytes) (v : α) (rest : WireBytes) : Prop :=
  f input = some (v, rest)

def leValue (bs : WireBytes) : Nat :=
  bs.foldr (fun b n => b.toNat + 256 * n) 0

def readU32 : Field Nat := fun input => do
  let (bytes, rest) ← takeBytes 4 input
  pure (leValue bytes, rest)

def readCount (minWidth : Nat) : Field Nat := fun input => do
  let (n, rest) ← readU32 input
  guard (0 < minWidth ∧ n ≤ rest.length / minWidth)
  pure (n, rest)
```

In the grammar, `n` is `readU32`, `flag` is one byte 0 or 1, `text` is a `readCount 1` followed by that many bytes checked as UTF-8, and `R` is the pair `(slot:n,index:n)`. Table labels `N`, `U`, `T`, `D` below annotate which table a row reference resolves against. `vec(k,X)` reads `readCount k` followed by that many `X`s; an unsigned integer field can be zero. `big` is `vec(4,n)` with a nonzero final limb when nonempty. This grammar describes source records before choosing any receiver handles. The declaration block size and members are in the directory, while the payload is a concatenation without repeated counts.

| Field in stream order | Grammar |
| --- | --- |
| Manifest prefix | ASCII `leap-kernel-section`, `n = 2`, toolchain[32], byte 0/1/2 for source/stand-in/stock-bootstrap, module `text`, direct `vec(36,(text,digest[32]))`. |
| References | Sparse `vec(36,(text,digest[32]))`. Entries have distinct resolved module indices and lie in the declared direct closure. |
| Names | `vec(1,name)`. Byte 0 is root, 1 takes `N,text`, 2 takes `N,big`. |
| Levels | `vec(1,level)`. Byte 0 is zero, 1 takes `N` for a parameter, 2 takes `U` for successor, 3 and 4 take `U,U` for max and imax. |
| Directory | `vec(37,block)`. A block has group byte, size `readCount 13`, content address[32], then size members. Each member is `N,flag,[n if flagged],n` (display, optional parent index in the block, universe arity). Size is positive; single group has size 1. Group bytes 0–4 are single, inductive, unsafe, partial, bootstrap-inductive. The last requires stock-bootstrap provenance. |
| Terms | `vec(1,term)`. The operands of tags 0 through 9 are respectively `n` (bound), `U` (sort), `D,vec(8,U)` (constant), `T,T` (application), `T,T` (lambda), `T,T` (Pi), `T,T,T` (let), `D,n,T` (projection), `big` (natural) and `text` (string). |
| Payload | For each directory member in order consume `flag,flag,vec(8,N),T,kind,identity`. These are unsafe, partial, universe parameters, type, declaration contents and retained identity. Require end of input. |

For a kind with byte 0 (axiom) or 2 (opaque) there are no operands. Byte 1 takes definition value `T` and a hint byte `0` (opaque), `1` (abbrev) or `2,n` (regular with priority). Byte 3 takes `n,n,vec(8,D),flag,flag,n,vec(8,D),U,U` for an inductive's parameters, indices, constructors, recursion, reflexivity, nested count, all formers, result and index level. Byte 4 takes `D,n,n` for a constructor's owner, parameters and fields. Byte 5 takes `n,n,n,n,flag,D,vec(20,(D,n,T))` for a recursor's parameters, indices, motives, minors, K flag, owner and ordered rules (constructor, field count, RHS). Byte 6 takes a text among `type`, `ctor`, `lift`, `ind`.

Identity byte 0 is absent. Byte 1 takes the opaque body's `T`. Byte 2 takes the 16 little-endian bytes of the theorem fingerprint. Byte 3 takes `n,n,vec(8,D),vec(8,D),n,flag,flag,flag` for the submitted former metadata (parameters, indices, constructors, all, nested, recursive, reflexive, unsafe). Byte 4 takes `D,n,n,flag` for the constructor metadata. Check `decls.rs::BlockReader::declaration`'s allowed pairs and group/provenance guards as the field validation relation. Structural parsing preserves the raw tag, index, ordered list and flag independently of that validation. In particular a structurally decodable stream with a forward reference need not replay successfully.

`decodeSection b` evaluates this record parser and requires an empty suffix. `encRows` enumerates the syntax tables, directory and declaration payload at product-qualified addresses, with the original manifest and sparse slot numbers. For a writer, the row enumeration, sparse slot order and digest fields are determined by the two encoder traversals in the [refinement](module-refinement.md). For an assigned external source, use its format projection, including its whole pools, and require equality to the decoded record under `ExternalBytesEq`. Source typing constrains the bindings represented by these records. It does not choose the bytes.

For the operational lemmas retain the event cut, acquired byte argument and preceding installed registry in the lemma telescope. A prefix is a suffix split of the *same* byte list. In particular the production parser never gets to supply the reference decoder for its own correctness proof. Use the following relation for operands, with both lookup functions indexed by table and returning `none` on a missing entry.

```lean
def resolveRef {α : Type} (self : TableKind → Nat → Option α)
    (deps : List (TableKind → Nat → Option α))
    (table : TableKind) (r : WireRow) : Option α := do
  if r.slot = 0xffffffff then self table r.index.toNat
  else
    let atSlot ← deps[r.slot.toNat]?
    atSlot table r.index.toNat
```

At a self name, level or term operand the permitted local lookup prefix depends on the field. For example, a compound level's level child uses only the levels already decoded, and a constant uses the complete directory and previously decoded levels. A term payload uses the complete term table subject to its per-field local-block bound. On a dependency row always use the selected installed table and its captured bounds. Relating `resolveRef` on source addresses to `resolveRef` on receiver handles requires a commuting square for each successful lookup and equality of the domains for each table.

## The section cases of the session theorem

For a fixed prefix retain the following intermediate judgments. They index the construction of the physical evidence in the table above. A “returned bind” means an equation for the extracted function including its returned state, inner result and outputs. A parse or encoding failure contributes only its actual suffix of effects.

- `WriterAt w e` binds the successful public commit at event w, the resolved imports, moved block vector, actual inner-commit return, the two encoders' row sequences, all emitted buffers, final hash, installed rows and outer-commit return in one witness e. Its defining equations include `decodeSection e.bytes = some e.records`, equality of each field in `e.records` to its physical producing operand at the appropriate encoder bind, and the registry lookup in the return. Fix local declaration addresses by flattening the block vector and dependency addresses by the resolved direct closure. The later theory lemma takes this same e and source receipts from these exact records.
- `ReceiverAt a e` binds the byte argument at acquisition a, successful open, sparse vector, the four parser returns, the final cursor, literal check, inner and outer closes. Its independent record value satisfies `decodeSection e.bytes = some e.records`. Its local address map is defined by directory reservation, and its dependency part by preceding installed registry records. Each member of e's input/output row relation carries the equality from the actual insertion or partial recheck and registration. The placement on occurrences extends through occupied roles using the address-to-role lookup. It is total on the assigned source's local and dependency addresses once `ExternalBytesEq` or the eligible writer's decoding supplies those domains.
- `HomeEvidence q s` takes a predecessor sub-cut s of whole records. It quantifies over each well-formed world with catalogue and semantic invariant on s, producing the constant, quotient or inductive evidence of the session interfaces at that *same* world. Staged readings reference the producer's actual scoped occurrence map. Keep an untyped receipt before settlement; at a retained settlement use its attributed checker verdict or synchronous package result. At a successful import collect the receiver evidence and source-side judgments per selected plan. The theory supplies the induced step at every required larger cut, including transported readings under the same role assignment.

Construct `defaultPlan` by recursion on the acquisition event: among eligible earlier writer events for the same bytes and identity, take the least index, and recurse on the selected writer's relevant dependency acquisitions. With no candidate use the leaf for this acquisition. Earlier writer events strictly decrease; traversing the finite direct dependency DAG decreases an installation ordinal. For arbitrary selected plans, induct in that same order, sharing a predecessor's physical placement and its semantic world on each repeated cut. Match overlapping sources by qualified addresses and the fixed common placement, then compare their transported operations using `SharedDependenciesAgree` and the theory's coherence lemma. Successful publication and import each have a physical conclusion on every live prefix. The semantic conclusions for section products use the selected writer projection; for imported cuts they are exactly `ReplayEq`, including the receiver seed, ordered safe extension, transported ledger and the universal quantifier over selected nodes.

## Comparing two origins of the same section

Index the comparisons by the selection. Generate an identification of qualified record addresses for each selected replay's local and dependency placement, for each selected writer and its corresponding source slice, and for inclusions of a record's home cut into a required larger cut. Compose these identifications only on their common domains. This includes a dependency reached via two edges of the direct-import DAG, and a dependency built afresh by two writers both used in the diagram. A plan's earlier-writer test compares bytes, checking identity and structural source dependency addresses. It permits different production histories at those addresses.

Distinguish two relations on the endpoints of such an identification. `SameSectionFields` means the independent decoding yields the same tagged, ordered records (with equal manifest identity), and each concrete reference is obtained by the corresponding address lookup. Derive it by determinism of `decodeSection`, `WriterAt` or `ReceiverAt`, and lookup in the dependency relation. For two projections of the same record, the proof compares owner address, field number and subject tree. No projection parameter omitted by the codec can be read from these bytes. `SameEntryAt` additionally compares the *chosen logical entry*: for the head renaming ρ forced by the qualified addresses, the target lookup at `ρ.apply η` equals `entryMapHead ρ (E.get η)`. Compare decorations and role maps along the same ρ. This is the dependency map premise of `replay_delta_envMap_sound`. Typed uniqueness of readings gives conversion and is insufficient on its own for the literal entry equation.

Construct the diagram with the selection, plans and outside assignment fixed. For a common encoded type or transparent body designate one reading on its home support and transport that reading along the required identifications. At an independent local safe theorem step, still use the actual submitted value's check at that local predecessor. Its type reading is convertible to the designated reading of the same signature, so retype the value and choose the designated type for `Entry.opaque`. A theorem fingerprint identifies an encoded field; it does not identify a submitted proof term. For an inductive with matching public bytes the field equality supplies stored signatures, rules, flags, and retained identity at matched roles. The common decoration and the local submission's written/expanded witnesses require the inductive correspondence theorem at that very choice. Its private expansion and scoped lookups are additional proof obligations.

When a connected set of these comparisons includes outside assignments, the roots are fixed parameters of the theorem. Their maps on any commonly forced address must satisfy the exact entry equation. Consider two receivers with earlier outside acquisitions of A, followed by imports of C built over one local A with the same bytes. Both dependency squares use the one entry chosen for the writer's A. A common choice in this diagram exists only if both fixed outside entries can map to it on the prescribed heads. The exact force of `SharedDependenciesAgree` on such local addresses, as well as coverage of the required source-side inductive judgments at a leaf, must be settled when instantiating the end-statement's root clause.

## Cuts and replayed rows

Use the following paper types on the theory side. A public imported-history node contains its acquisition event and the entire list of blocks in directory order. Its projection to the theory diagram folds `ModuleCut.push` in that order. Intermediate block prefixes are internal to the induction. An empty list returns the predecessor world and leaves the acquisition, its product and its placement on dependencies in the public journal.

~~~lean
structure ReplayRow (H : Type) where
  address : RowAddress
  blockIndex : Nat
  memberIndex : Nat
  addressMember : BlockMember
  atReceiver : Placement
  display : H
  key : H
  installed : RowView H
  cells : Cells H

structure ReplayBlock (H : Type) where
  epoch : Nat
  importEvent : Nat
  sectionId : SectionId
  blockIndex : Nat
  groupTag : Fin 5
  rows : List (ReplayRow H)

inductive ModuleItem (H : Type) where
  | submitted (q : RecordView H)
  | replay (b : ReplayBlock H)

inductive ModuleCut (H : Type) where
  | fresh (epoch : Nat)
  | push (pred : ModuleCut H) (item : ModuleItem H)
~~~

The receiver equations require a row's address to be the section's declaration address at the flattened directory index. Its block and member indices refer to the unflattened directory, its address/member pair equals the field read there, its key equals the installed signature's name and its flags are the two fields of that installed row. Take the display from the directory. Read the placements directly from these rows. The block tag alone gives no uniform safety equation for all the members of an arbitrary inductive directory. For a semantic source the correctly classified roles, flags and auxiliary metadata come from the writer or leaf judgments.

The occurrence index for a replay block starts at the sum of the preceding blocks' occurrence spans in that import. For an ordinary singleton its span is one. For a typed inductive use the public vector of §3.2, of length \(m+C+m+N\), then the unmatched changed keys in structural order. Occupied roles take their original index, omitted roles reserve a hole, and the diagnostic suffix gives the other rows distinct indices. Other groups use their prescribed member order and changed-key suffix. Record the correspondence with the directory by member, key, kind and owner. With two formers and a constructor of the first former, the second former has public index one even when the constructor precedes it in the directory. For a physical directory without matching public metadata, retain all rows and their directory addresses in the receipt. A semantic identification with expected public roles additionally requires the corresponding source equations. Never infer a logical role at a diagnostic slot. At a local submission use the session role vector and its own introduction event.

## Cells and bindings for a section source

Instantiate the common handle type with \(\mathbb N\). The adapter for a physical input takes the unsigned value of each actual handle. Preserve every reachable cell root, its ordered children and the public table lookup at each used handle. Missing cells map to missing cells. The inverses on the image are the original bounded handles. The session interface's two inductions on a reading apply with this change of indices. Virtual roots can then use the same reading judgments across a selection containing several independently sized sections.

For a decoded leaf enumerate its direct dependency DAG once, visiting the direct list in order, outputting a section after its dependencies, and skipping an identity already emitted at its proven common address. Within each section take table order. Give every qualified name, level, term and declaration row a virtual slot in its respective operand domain. In the name pool reserve disjoint ranges for structural name slots and declaration slots. Allocate all slots before filling cells, since a term can refer to an already reserved declaration whose payload occurs later. Give virtual placements a fresh epoch disjoint from all physical allocations in the finite prefix and distinguish leaf occurrences even when assignments choose identical bytes. Within the leaf use the section, block and member address-to-occurrence map. A dependency shared by paths to that leaf keeps its one placement.

Fill the structural name cells from the tagged prefix and final component. For a declaration slot copy the name constructor of its directory display and point its parent, if present, to the structural name prefix. Set a separate partial function `boundAddress` at that slot to the qualified declaration address. Fill each level and term by constructor, resolving the operand in its encoded table. A universe parameter and a signature's parameter vector take structural name slots. A constant, a projection owner, a rule constructor and a member link take declaration slots. Two declarations can have identical display cells and distinct bound addresses. A binder record carries only the information the codec actually emits. Names, levels and terms may intern to the same receiver handle. These facts give the four maps of `Reloc` on their used domains by composing source-slot lookup, the qualified address lookup and the installed receiver handle. Functions can be extended arbitrarily off the compared domains, where no reading hypothesis uses them.

Define a capture's binding table by two graphs. For an explicit declaration operand, `resolveAt capture n` follows its actual physical key in the captured effective map, or its `boundAddress n` in a qualified source, and tests access at that stage and scope. For a spelling `supportAt capture k` also tests selection of the exact key by the captured route and the support prescribed for the originating reading. Both functions take the capture. A route to a minted but uninstalled key can change the second graph. Each successful graph edges to an occurrence, whose coordinate is looked up separately. Distinctness in `CutWF` is distinctness of these lookup keys at a cut. Structural equality of two displays supplies no such distinctness. For an introduced row retain its historical binding table, so a later change of current route does not change an earlier reading. On a qualified leaf the source assignment supplies implicit binding and stage facts absent from the exposed records.

## Origins of the selected items

~~~lean
structure Origins (H : Type) where
  OrgRec : Type
  orgRec : ModuleItem H → OrgRec
  home₀ : OrgRec → ModuleCut H
  homeItem : OrgRec → ModuleItem H
  home_self : ∀ κ, orgRec (homeItem κ) = κ
  org : Placement → Placement

def Origins.home₁ (O : Origins H) (κ : O.OrgRec) :=
  (O.home₀ κ).push (O.homeItem κ)
~~~

Start with placements in required physical cuts, their required projections and selected source slices. Put an edge between the occurrences of a retained item in two such projections, between the writer/source and installed members of a selected acquisition, and between dependency rows at qualified addresses that the structural plan requires to coincide. Each edge carries the whole item's member bijection. Take connected components under these edges. An unlinked local item is its own origin. Choose a representative item in each component and define `org` by following its member bijection to the representative. Independence of path and injectivity within a live cut are obligations on this construction. On directory edges, composition follows the identical section and member address. On the local side use the one registered module identity and insertion per native row of that live history. A restored checkpoint reuses its saved addresses and drops later installations. For two projections of a local block use its own introduction and public-role indices. An embedding on rows is thereby determined by equality of their origins. Its domain contains only the rows of the source cut.

For each component choose a home with evidence over its actual support. Order a section's homes after its direct dependency homes and by the earlier blocks within its delta. A standalone local step can depend on earlier retained submissions. The induction requires the resulting dependency order on components to be well founded, including checker reads and private submissions, as well as payload references. A selected external assignment can fix a home even when its acquisition occurs later in the physical prefix. Applying independent local checker evidence, matching its retained fields, and equating entries at fixed external anchors are the separate obligations in “Comparing two origins of the same section.” When the available checker proof uses the full predecessor, that predecessor is a possible home for a selected full-input judgment. A required writer slice omitting some of that support still needs a proof at a contained home. A proof only at the full predecessor leaves the writer conclusion open.

## Quotient groups at an introducing capture

~~~lean
structure QuotCapture where
  row : Placement
  kind : KQuotKind
  eqFormer : Placement
  eqCtor : Placement
  family : Option Placement
  mk : Option Placement
~~~

Take these occurrences from the actual successful prerequisite lookups. The type arm has neither optional dependency. Each member has a family, and precisely the two eliminators have a constructor prerequisite. Keep the physical safe flags and the canonical raw signature at the routed slots in the refinement evidence.

For each introduced type at placement \(o\), `QuotGroups W` requires `W.coord o = some (.quotTy ηQ)`, the captured Eq former and constructor roles of the same one-former canonical Eq block at \(ηE\), and `(W.E.get ηQ).eqHead = ηE`. For a member with captured family \(o\), require its row to have `quotRole kind ηQ` and its checked Eq to be that family's Eq. For each eliminator require the captured constructor to have `.quotMk ηQ`. These equations persist after head renaming. Q1–Q4 of the session theory apply with these explicit slots. To apply T9 at a fresh member, the target predecessor must also satisfy `∀ p, W.coord p ≠ some (quotRole kind ηQ)`. This is a global statement about the retained placements. A successful scoped lookup checks visibility only in its own module closure.

Consider a section containing Eq and the quotient type and a dependent section containing its constructor. Both can occur in the history while a root view sees only the first. The copied constructor's signature uses the visible quotient type. The older hidden row and the copied row would then require the same constructor role in one catalogue. This is the outstanding role-vacancy case for X0(b) as well as for local admission. A ruling on the kernel admission and replay condition or on the global coordinate requirement is needed before using this arm in the module theorem.
