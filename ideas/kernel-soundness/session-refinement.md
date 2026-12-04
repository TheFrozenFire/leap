# Session theorem refinement for M1–M3 and local M4

**Unsigned working paper.** Source references for Lean are relative to `kernel/verification/refinement` at `835d327e5a`. Rust references are relative to `kernel/src` at `55f09f3508`. The string-query change and the linkage of diagnostic `map_err` require a different extraction before a theorem about that image can use their equations.

## Returned prefixes

The signed endpoint for this milestone is the following predicate, specialized to the calls actually in scope. It retains the order of quantifiers in `src/LeapRefinement/EndStatement/Statement.lean:789–792`. A single diagram can witness every selection of a prefix. Construction of a prefix realizing either closed transcript is owned by the extraction and host milestone.

```lean
def SessionReturns (b : BuildIdentity) (A : Call → Prop) : Prop :=
  ∀ p : RustPrefix, (∀ ev ∈ p, A ev.call) → ExecPinned b p → Live p →
    (∀ o ∈ observations p, PhysicalAt p o) ∧
    ∀ J : Selection p, ∃ D : WorldFamily p J, FamilyOK D
```

Use the seven tier-one calls, the three tier-two calls, the three tier-three calls, and `inspect`, `viewOp`, `releaseMem`, `takeRelease` from `src/LeapRefinement/EndStatement/Calls.lean:690–713`. Quantifying over subalphabets is valid by restricting membership at each call. If future constructors enter tier four, use the explicit four constructor families for this statement. The two inputs to the last composition are the proved physical structure and the proved semantic structure. Use `kernel_physical`, `session_semantic`, and the one diagram's `SemInv.familyOK` for each `J`, as in the final proof of `src/LeapRefinement/Session/Semantic.lean`. The inductive and native results are dependencies at their specified interfaces.

## Signed diagram and pure diagram

Write `v` for the structural projection of histories, `qv` for records, and `realize h W` for the signed world with the environment, head coordinates and inductive decorations of `W`. Its table at each signed scope is computed from `v h` and that scope's projected cells. The two projection equations are `v (.fresh i) = .fresh i` and `v (.snoc h q) = .snoc (v h) (qv q)`. The coupling used by the adapter has the following form, with names from the theory paper.

```lean
def Represents (D : Diagram) (TD : TDiagram U32) : Prop :=
  ∀ h (hd : D.inDom h), ∃ ht : TD.inDom (v h),
    D.world h hd = realize h (TD.world (v h) ht)

def SessionDiagramCoupled (fullInd : Bool) (D : Diagram) : Prop :=
  ∃ TD : TDiagram U32, Represents D TD ∧
    ∀ t (ht : TD.inDom t), CutOKT index fullInd TD t ht ∧
      CutSem index t (TD.world t ht)
```

Set `C p D := SessionDiagramCoupled fullInd D` and `M p ev iid pre D := SessionDiagramCoupled fullInd D`. The twelve non-settling preservation fields and both queue-boundary fields return the input proof unchanged. A drop in `HostFrameBetween` needs no semantic coercion. In the seed case take the pure seed diagram. Its membership witness at each fresh cut is the same allocation number. Its coordinate, decoration, resolution and support functions are constantly absent because the catalogue is empty. To prove equality to the signed seed at Fresh.lean:18–31, use structure extensionality, then function extensionality at the scope and each lookup argument. In resolution, case on the decoded key; both branches return none since the row list is empty. In support, split on spelling membership; both branches likewise return none. Coordinates and decorations reduce definitionally, and their proof fields agree by proof irrelevance. The physical provenance of unjudged jobs and frames belongs to the reachable-prefix induction below.

For one cursor step let `k := .snoc h q`. The skeleton has `hh : D.inDom h`, the existing diagram's `CutOKCore` at every old cut, and a physical derivation of this record's receipt. Obtain `ht : TD.inDom (v h)` from `Represents`. First split on `D.inDom k`. If it holds, choose `D.world k hk`. Every world of the extension equals the corresponding old world by `Diagram.extend` at `src/LeapRefinement/Session/Diagram.lean:38–50`. For its only new membership case substitute `k` and use `hk`. Its `CutOKCore` follows by `CutOKCore.mono` along `extend_le`. The same `TD` witnesses the new coupling.

When the signed cut is new, split on `TD.inDom (v k)`. In the positive branch the existing pure world at `v k` witnesses the new signed world after `realize`. In the negative branch apply the theory arm to `ht`, the physical record's evidence and this precise nonmembership. Extend `TD` at `v k`; `extend_le` preserves all old worlds and its membership proof irrelevance identifies the predecessor lookup. In both branches the signed extension chooses the requested world because the signed cut is new. For each old signed membership transport its coupling equation along pure `extend_le` or reflexivity, and for the new member use the selected world's definition. This construction establishes an inclusion of visited cuts. It works when the projection identifies two different raw records.

To establish signed `CutOKCore` at the new member, use the pure successor's step and `CutOKCore` of the signed predecessor, transported along signed `extend_le`. For every decomposition ij.Q = pre ++ q :: tail, the physical induction supplies CutWF at the projection of (ij.H.appendSubmitted pre).snoc q. Save the captured prefixes of the retained cut at checkpoint. On rollback compose those prefixes with exact restoration of the saved node, metadata, level and key cells, then use transitivity for later growth. This assertion concerns the retained cut and each prefix of its queue. Reinsert this occurrence's physical row shape from its own original `declare` event. Pull back scope lookups and readings by the interface bridge; those include coherence of alternative readings in `TypedRead`. For the ledger, induction along the signed cut yields the predecessor belonging to each listed axiom. In the snoc case distinguish membership in the old list from membership among this record's axioms by `List.mem_append`. Old membership uses the induction hypothesis; new membership has predecessor `h`, whose image is the predecessor of `v k`. The projection preserves epoch, event number, row index, arity, kind, cell views and list order. Match introduction-world lookups through `Represents` at these actual ancestors. `D.closed` gives their signed membership. In the backward direction, use the same list decomposition to lift the pure row witnessing each axiom head to its signed occurrence. Each installed key decodes by reachable row validity, so `filterMap` loses no row. This avoids assigning a signed world to any raw cut solely because its view happens to equal a visited one.

## Physical inspections, view names and memory

For an input with `EnvRows inp.env rows`, `NameTablesOK inp.env`, in-memory term and level arenas, live view-free name keys, and empty view copy and local maps, the following arguments discharge the physical conclusions. They apply equally to a failed input. The structural premises here must be derived after every returned call, including an error return.

* For `getDecl`, `get_decl_spec` proves that a returned `.Ok d` is equivalent to `rows n = some d`. Substitute into `EnvRows.map`. For a returned `.Err e`, case on `rows n`. The `some d` case gives two incompatible results of the same call by the reverse implication; the `none` case gives the required lookup by `EnvRows.map`. Rust selects the dense table when present at `env.rs:628–638`; its agreement is precisely `EnvRows.dense` at `layered/Layered/Check/EnvOK.lean:42–54`.
* For `nameKey`, unfold `name_key_spec` and `Environment.name_key`; index the name-key arena. Use the proof of `arena_index_cell` at `layered/Layered/Check/M4Framing.lean:3252–3276` as a shared lemma, since the current declaration is private. For `nameText`, `getLevel`, `getNode` use `name_text_spec`, `get_level_spec`, `get_node_spec` at lines 3279, 3307 and 3316 of the same file.
* The names and name-key arenas have equal length by `NameTablesOK` at `InternName.lean:87–94`, so liveness in the key arena also bounds the text index. For `nameCount` and both `termCounts`, apply `name_count_spec` or `term_counts_spec` at lines 3299 and 3325. Rewrite each modulus using `Nat.mod_eq_of_lt`: `InMemoryArenaWF.bounded` is `arenaLen a ≤ Usize.max` and `Usize.max = 2 ^ Usize.numBits - 1`. The same comparison already appears in `src/LeapRefinement/Terms/Arena.lean:159–173`. This proof does not need a separate 64-bit bound.
* For `visibleConstant` use `visible_constant_empty_local` at line 3345 and the empty lookup to construct the second disjunct of `RoutesTo`. For `declared` use `declared_spec` at line 3379, rewrite its routed name by the empty-local lemma, and substitute `EnvRows.map` for `rows`. Its visibility conjunct follows from `moduleViews_visible_none` at line 3413 (Rust `parse/views.rs:222–225`). In reverse, inversion of `RoutesTo` excludes its first disjunct using the empty lookup and identifies the key in the second. For `repeated`, both maps answer `none`. Unfold the two `contains_key` calls through their option lookup and `isSome`; the return is false and both alternatives of the specification contradict the empty lookups. For `viewGeneration`, `view_generation_spec` is definitional. The Rust reads for these four operations are in `parse/views.rs:683–687,821–823,849–851,861–862`.
* For `declarationName`, substitute `inp.views.current = none` in the extracted return. The result is `inp' = inp ∧ ret = n`. The direct lemma is `declaration_name_no_view` in `75d7010c5a:src/LeapRefinement/Session/Queries.lean:280`; the Rust return precedes every write at `parse/views.rs:697–710`. Supply `RoutesTo` from the empty local lookup when bridging to the earlier boundary.
* For `displayName`, the length-zero guards return `n` with the input intact at `parse/views.rs:826–830`. To establish `DisplayOf inp keys n n`, induct on the numeric slot with the assertion for every live slot of smaller index. `arenaCell_of_lt` yields its key. At root apply `DisplayOf.root`; at a string or numeral apply `strSame` or `numSame` with the induction hypothesis for the proper parent. The two empty lookups give `NotCopy` at each node. The extra structural invariant for this induction is `keys i = some (.Str p s) → p.val < i` and its numeral counterpart. It holds at allocation with a single root. Structural decoding is injective on occupied slots: invert the two name derivations at a common decoded name, apply the parent induction hypothesis in the string and numeral branches, and recover the same key. UTF-8 success determines the original bytes and the big unsigned type has one natural-valued field. The key-to-slot direction of `NameTablesOK` at `InternName.lean:92` now forces equal slots by functionality of `internGet`. This argument also applies to the frozen worker name cells when their lookups equal the dispatch capture. On an occupied interned key use preservation of its old cell. On a fresh key use liveness of its parent and the fact the new index equals the old length (`env.rs:470–476,507–517`, `InternName.lean:259–272`). The invariant must include names constructed internally by packages. A rollback to a prefix preserves the inequalities on exactly the retained cells.
* For `releaseMemErr`, unfold `transaction_ready` and the jobs/pending guard; each refusal returns the pre-state. For `takeRelease`, unfold the generated one-field update. Both proofs are in `75d7010c5a:src/LeapRefinement/Session/Queries.lean:248–277`. For `releaseMemOk`, invert those same tests. The update clears only `stores`; `checks` stays as it was. For the trim bind apply `trim_decoded_pages_unpacked` with `ArcGetMutLaw` and all nine components of `InputUnpacked`, which survive the stores update definitionally (`M4Framing.lean:4046–4055,4076–4079`). Substitution gives identical declaration and arena lookups and establishes the stronger boundary. Rust is `parse.rs:2028–2040`.

## Queue history and the checker input

Project the logical queue onto records which create a safe ordinary checker job. Retain the index into the unfiltered queue, the declaring event and the captured job for each result of the projection. In a ready session split that list, in order, into the already joined jobs, the jobs belonging to the pending batch, and `inp.jobs`. The middle list is empty when `pending_batch = none` and otherwise equals `pb.jobs.val`. For a joined ordinary record with predecessor h, retain the actual check-time `Wp, g, nodes, levels, keys`, its job and its original index, together with `DeclMetaleanSound Wp g job.decl job.value job.theorem` and `Ready h nodes levels keys Wp g (DeclInputNames Wp job.decl job.value)`. The first proof is universal in the eventual logical world (ParseSoundness.lean:552–575). The second relates that same physical world to this record’s predecessor. It remains usable after the dispatch snapshot is released. For the middle list retain the dispatch event's frozen terms, environment, starting store and the handle-to-closure implication. Each ordinary job's spelling context comes from immediately before its own row's insertion at `parse.rs:1361–1365`. For inline quotient and inductive checks retain the declaration event itself, at its unfiltered queue index (`declaration.rs:293–302`). Flagged records occupy their ordinary place in the unfiltered queue and consume no worker result. A duplicate extends neither list.

On a safe ordinary install append to the last list. Below threshold the extracted state updates only the queue and installation state. At the threshold the opening `finish` joins the middle list. An accepted join transfers its entries, still indexed by their original positions, to the first list. Dispatch takes the entire last list into the new batch and empties that last list (`parse.rs:1366–1369,2065–2084,2141–2150`). If an automatic submit fails while joining the prior batch, the new row and new job may both survive the error (parse.rs:1364–1369). Switch the input to the poisoned case, preserving settled rows, checkpoint data and structural invariants without requiring ready-queue correspondence. On rollback discard all three lists after its ignored finish; a saved checkpoint itself has empty lists because its opening flush succeeded. On a successful flush, `flush_ok` gives the opening join, optional dispatch, and closing join with exact intermediate inputs (`layered/Layered/Check/EntryPointsSoundness.lean:3822–3843`). Explicitly join the previous batch even when jobs have accumulated since dispatch. `submit_jobs_ok` returns the exact job list and the checking snapshot at dispatch, equal node and level cells on the frozen base, and the worker-entry conclusion conditional on the corresponding handle returning (`EntryPointsSoundness.lean:2766–2833`). The actual store is popped at dispatch (`parse.rs:2160–2171`). A final worker order is converted to the original positions by the return's coverage check (`parse.rs:1961–1985`). Only then traverse the full logical list in order, pairing each ordinary record with its indexed check. `Input::finish_package` checks synchronously and clears the checker store (`parse.rs:1148–1152`).

A snapshot environment can contain safe rows declared later than the job. Restrict its footprint to the record's strict predecessor, prove that all of the job's reads agree there, and use that job's own captured context. Physical presence in the dispatch snapshot alone cannot establish that an earlier world has a coordinate for a row. A ready input can carry a stale cached context immediately after rollback. `parse/transaction.rs:563–571,594–599` restores arenas and marks the cache dirty. `parse/views.rs:804–818` refreshes at the next capture. `WorldAgreesC` and `EnvOK.reservedNamed` must be instantiated at an actual check, with the appropriate context.

## Returned worker diagnostics

The external specialization at `generated/Kernel/FunsExternal.lean:350–356` is called on both verdicts. In both branches `settle_batch` installs the term state it returns (`generated/Kernel/Funs.lean:62403–62411`). Here are the required equations for the specialization, with `mapErrDiag` denoting that exact constant and `importDiag := Kernel.error.ErrorDiagnostic.import`.

```lean
mapErrDiag (.Ok x) t = Result.ok (.Ok x, t)
mapErrDiag (.Err e) t = (do
  let (e', t') ← importDiag e t
  pure (.Err e', t'))
```

On an error, the bind preserves outer Aeneas failure or divergence. On an outer return it yields the actual import derivation. No assumption of existence of a returning worker is used here. Both equations are absent from the pinned image and from the staged integration image at `6c262ae8e9`. The extraction worker owns the linkage. The present `hMapErrOk` at `EntryPointsSoundness.lean:4237–4239` constrains only an output tagged `.Ok ()`. `TermsExtend` at `src/LeapRefinement/EndStatement/Statement.lean:951–953` asserts preservation of old node and level cells; the physical induction also needs the meta cells, index metadata, arena shapes, and checkpoint prefixes.

For the extracted import body invert its return at `generated/Kernel/Funs.lean:100183–100209`. With no captured storage it returns the original terms. With captured storage it starts the importer with the original terms and empty source-to-target tables, imports the exception, then imports each provisional signature's type. The Rust loops are at `error.rs:366–385,461–489,491–537`. In a returned execution the expression and universe loops visit children before constructing parents. Maintain that each index in the importer caches designates an occupied target cell, and every prior target node, meta and level arena is a prefix of the current one. On an already memoized entry the target is identical. A not-ready entry pushes work without changing the target. A ready universe rewrites child arguments to the cached target indices and calls the level builder. A ready constant translates each universe by the level loop, then calls `Terms.constant`. Every other expression rewrites its recursive children and calls `Terms.node`. Apply the corresponding physical builder preservation lemmas to the rewritten node, and insert its actually returned index in the cache. Use induction on the finite returned loop derivation for these invariants; no termination claim for arbitrary input is needed. Fold the same invariant through exception fields, both local-context vectors and provisional types. A worker-private and a caller slot with equal numeric value may contain different nodes; the source test in `error.rs:560–610` exercises precisely this case.

Busy rollback ignores the Rust verdict of `finish` and needs preservation on either Rust result before it clears jobs and freezes and rewinds (`parse/transaction.rs:561–574`). Its physical proof has to use the exact saved snapshot, the proper-prefix relation on *all three* arena value lists, and the undo journals at the consumed frame. These are separate hypotheses in `layered/Layered/Check/Transaction.lean:989–1004`; its existing theorem explicitly assumes no pending batch. Commit and rollback against the wrong token perform their ownership test before any of these writes (`parse/transaction.rs:518–535,561–563`).

## Builders and the two returned representations of a constant node

For the node field the boundary requires literal equality of the returned cell, including the option around a constant's level vector. Strengthen the intermediate comparator lemma to `UniverseArgs.same a b = ok true → a = b`. In its existing proof the mixed option cases are already contradictory (Terms/NodeEq.lean:78–103). In the two-present case extract equality of the vector lists as in that proof and use extensionality of the proof-bounded vectors. In the two-absent case use reflexivity. Next strengthen `verified_node_eq_same_true` (same file, line 149) to literal equality. Reuse its same-constructor inversions. For constants apply the strengthened option lemma at the comparison itself; for numerals the model at models/KernelModel/BigUintTypes.lean:7 has only the field val; for strings use the existing string equality conclusion. On every other matching constructor, substitute the equal scalar children. Unmatched constructors cannot return true.

Replace the witness used inside `matches_hint_true` by the exact cell equation (Layered/Terms/Build.lean:27–45). Carry it through the two searches by induction on the returned loop derivation: a hit uses the comparison, a miss uses the induction hypothesis, and a fresh append returns the requested cell by `push_both`. Retain the old `Found` conclusion for consumers by pairing the requested node with reflexivity. This proves the strengthening of `terms_node_spec` at line 314 without requiring a second reachable invariant about all stored level-argument vectors. Unfold the public wrapper and substitute the returned terms to frame the declaration map and poison bit. For the name builders use `intern_name_tables` (InternName.lean:259–262), which already returns the literal key cell, on the returned intern call. For a fresh name the update is confined to the name structures and checking cache (env.rs:470–521), and on an occupied key the intern call returns the old slot.

## Quotient receipts

In the typed quotient branch of declaration.rs:297–301 the signature conversion copies the name, parameters and type directly and rejects repeated parameters (declaration.rs:167–189). In quotient.rs:19–112 every check borrows the same declaration and the final insertion moves it verbatim. Finish the successful receipt with its original flags, empty identity and singleton delta by map extensionality at the inserted key and at every other key. The absence of removals is forced by MapDeltaMatches. The duplicate path runs before this branch and contributes no settlement record.

For the type tree, use the result `RawTermDenotes (arenaCell inp.t.scope.nodes) decl.ty (quotSigRaw …)` at EntryPointsSoundness.lean:7541. Project constructors of the returned derivation; the four possible targets contain only bound variables, sorts, constants, applications and products. In each target the first sort mentions level u, and in the lift case the third domain mentions level v. A node in the original arena cannot refer to a subsequently appended level: take its original level cell using the stored sort's level bound, and use the forward level-arena extension to identify that cell with the parameter cell in the checker at lines 7539–7540. Slot zero is the occupied zero universe. The required quotient and constructor rows follow at lines 7542–7545. The Eq row and its constructor are checked for safety at quotient.rs:87–88. Recover the structural names for the prerequisites from their fixed unescaped spelling and the name-table interning equation. The resulting evidence uses the original call’s cells even if the package checker grew a separate working arena.

## Queries at the two arena captures

Fix the settled cut and its world. Use `Ready` and its agreement lemma at the checker state specified by the appropriate query theorem. After the opening flush the physical catalogue is exactly the cut, so any physically present safe row in a query footprint already occurs in that cut, even when a query opens new terms for locals. In the true conversion case with positive binder count the theorem uses the engine immediately after opening the operands, `ck1.en`, and returns `inp'.t = ck1.en.t`. For positive weak-head and inference results the final bound checker is `ck'.en`. The two argument handles of conversion are interpreted with the same first-operand telescope (parse/query.rs:56–86).

Given a signed reading of an expression, derive its projection companion by induction on that reading. At bound, free, sort, constant, natural and string nodes use the corresponding constructor on the same cell. At application, lambda, product and let use the constructor on the child induction hypotheses. At a projection reuse its exact owner, coordinate, decoration, constructor uniqueness and field index, take the subject induction hypothesis, and use the second conjunct of `TelescopeProjOK` from EndStatement/Syntax.lean:584–594,662–675. Unfold `SrcFieldMentioned` (line 574) and `SrcFieldUsed` (Nbe/Motives.lean:361–366); they give the same witness k, bounds and mentions equation. This supplies `PropProjTelescopeOK` (lines 372–380) with the actual permutation, as required by `ExprProjTeleOK.proj`. Induct on `PeelTeleDenotes` to obtain `PeelTeleReads` at the checker cells. At nil use nil; at snocVar transport the domain reading, at snocLet transport both domain and value, and supply their projection companions by the preceding argument (Check/Query.lean:912–928).

Split on the natural value of the binder count. At zero, peeling returns the empty list and the operand itself. Inversion of the source peel leaves the empty telescope and reflexive substitutions. Apply `whnf_under_zero_sound`, `infer_under_zero_sound` or `is_def_eq_under_zero_sound` (QueryRead.lean:118,270 and Query.lean:180). In weak-head and inference cases use the returned expression, its typing and its universal comparison with competing readings to construct `TypedRead`. Take no returned domains and apply `ReturnedDomainsMatch.nil`. For true conversion instantiate both theorem input types with the given common type. At positive binder count use `whnf_under_sound`, `infer_under_sound` or `is_def_eq_under_sound` (QueryRead.lean:574,775 and Query.lean:1239ff). Lift the operand peel by `peelWrittenBinders_mono` (Query.lean:554); use the preceding induction for its telescope. For inference transport `SafeScopedExpr` constructor by constructor: transport each occupied cell, preserve the successful resolve/coordinate or support/coordinate pair, and induct on each finite level derivation; constructors exposing a literal transport only the spellings they actually assume. The output peel and returned-domain comparison use the full checker cells. For each returned domain carry its positive reading and typing, and move every competing public reading into the checker table before using its coherence proof. Apply this through both snocVar and snocLet with the same prior substitutions. For the inferred operand reading shrink back to the source cells; transport competing source readings forward to use coherence. The weak-head case transports its given operand reading forward only. A successful false conversion supplies True under the common outer quantifiers. A returned Rust error reaches a physical branch: the opening flush may have poisoned the input, or after a successful flush the checker installs its final terms even when open, reduce, infer or check_levels refused (parse/query.rs:15–52). The postcondition for typing queries imposes no semantic result on those errors.

## Agreement of a checker state with the world at its cut

In this section MO is Layered/Nbe/Motives.lean, IB is Layered/Check/InductiveBridge.lean and EPS is Layered/Check/EntryPointsSoundness.lean under the layered source directory.

### Setting

A check is a run of the checker on a physical world `Wp : Layered.Nbe.World` (MO's `World`: `node`, `srcLevel`, `level`, `decl`, `known`, `natOp`, `authorized`) with a spelling map `g : GenContextC` and key names `K`, reading node, level and key cells `nodes`, `levels`, `keys`. Write `c := cellsOf nodes levels keys` for their view. The check is for a cut `h : Cut U32` (the strict predecessor of the record being checked, or the settled cut of a query) and a theory world `W` at that cut. `viewRow d` is the view of a physical row's `DeclInfo` (parameters, type, kind, the two flags) and `RowView.toInfo` the same four fields of a row view, so `viewRow d = r.row.toInfo` says the physical row at a slot is the cut's row.

The logical world the checker's theorems are applied to is the concrete counterpart of `W.logical index hE h c ps hnd` (interface, section 1.2): environment `W.E`, table `W.chk index h c`, cells `nodes`, `levels`, parameters `ps`, with any two flags. Call it `Lc W hE h nodes levels keys ps hnd u p`.

### Readiness

```lean
structure Ready (h : Cut U32) (nodes : Nat → Option expr_ast.Node)
    (levels : Nat → Option level_ast.Univ) (keys : Nat → Option env.NameKey)
    (Wp : Layered.Nbe.World) (g : GenContextC) (K : U32 → Prop) : Prop where
  /-- The check's cells extend the cells every row of the cut was installed in. -/
  cellsLe : ∀ r ∈ h.rows index, CellsLe r.cells (cellsOf nodes levels keys)
  /-- One slot per name. -/
  canon : ∀ s s' nm, decodeName index (cellsOf nodes levels keys) s = some nm →
    decodeName index (cellsOf nodes levels keys) s' = some nm → s = s'
  /-- The physical world reads these cells. -/
  nodeEq : ∀ e nd, Wp.node e = some nd ↔ nodes e.val = some nd
  srcLevel : ∀ l u, Wp.srcLevel l = some u → levels l.val = some u
  levelEval : ∀ l v, Wp.level l = some v → RawUnivEval levels l v
  /-- Every safe row of the cut is the physical row at the slot that names it. -/
  rowAt : ∀ r ∈ h.rows index, r.safeRecord = true →
    ∀ s, decodeName index (cellsOf nodes levels keys) s = some r.name →
      ∃ d, Wp.decl s = some d ∧ viewRow d = r.row.toInfo
  /-- Every safe physical row the check can reach is a safe row of the cut. -/
  footIn : ∀ n d, CFootprint Wp g K n → Wp.decl n = some d → d.Safe →
    ∃ r ∈ h.rows index, r.safeRecord = true ∧
      decodeName index (cellsOf nodes levels keys) n = some r.name
  /-- A spelling the context resolves to a physical row is resolved at that spelling's own name. -/
  spellName : ∀ sp ∈ fixedSpellings, ∀ n, g.resolve sp = some n → (∃ d, Wp.decl n = some d) →
    decodeName index (cellsOf nodes levels keys) n = some sp
  /-- The context resolves the spelling of every safe row of the cut. -/
  spellAll : ∀ sp ∈ fixedSpellings, ∀ r ∈ h.rows index, r.name = sp → r.safeRecord = true →
    ∃ n, g.resolve sp = some n ∧ decodeName index (cellsOf nodes levels keys) n = some sp
  known : GenKnownMatch Wp g
```

`Ready` mentions no world of the theory and no typing. It also needs, of the cut alone, one fact beyond the theory plan's `CutWF`: every row of a safe record is safe (`r.safeRecord = true → r.row.Safe`); the theory plan's `RecordShape` has it for constants and quotients and states it for blocks.

### The lemma

```lean
theorem agrees_of_ready {h : Cut U32} {W : TWorld} (hwf : CutWF index h) (hE : EnvWF W.E)
    (hC : CatOK index h W) (hS : CutSem index h W)
    {nodes levels keys} {Wp : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop}
    (hR : Ready h nodes levels keys Wp g K)
    (hNat : NativeAt h W hE nodes levels keys Wp)          -- the extraction milestone's native clause
    (hStr : StringAt h W hE nodes levels keys Wp)          -- the conditional string clause, section "Strings"
    (ps : List U32) (hnd : ps.Nodup) (u p : Bool) :
    WorldAgreesC Wp g K (Lc W hE h nodes levels keys ps hnd u p)
```

`NativeAt` is exactly the `nativeSound` field of `WorldAgreesC` (MO:913–926) for `Wp` and this logical world; the extraction milestone proves it from `hS.rows` and `hR`. Proof, one field of `WorldAgreesC` (MO:862-960) at a time. Write `B := W.chk index h c`. Two facts are used throughout.

*(a) A resolved slot is a safe row of the cut.* If `B.resolve n = some occ` then, unfolding `onCoordinates` and `resolveAt`, `decodeName index c n = some nm`, `atName (h.named) nm = some occ` and `W.coord occ` is defined. By the theory plan's T1 (names are `Nodup` by `hwf`) there is `r ∈ h.rows` with `r.name = nm`, `r.occ = occ`; by `hC.dom`, `occ ∈ h.safeOccs`, and since placements are `Nodup`, `r.safeRecord = true`. By `hR.rowAt`, `Wp.decl n = some d` with `viewRow d = r.row.toInfo`, and `d.Safe` because rows of safe records are safe.

*(b) A safe-record row named by a fixed spelling is supported.* If `r ∈ h.rows`, `r.safeRecord = true`, `r.name = sp ∈ fixedSpellings`, then `B.support sp = some r.occ`: `supportAt` is `atName` at a fixed spelling, T1 gives `r.occ`, and `W.coord r.occ` is defined by `hC.dom`. Conversely `B.support sp = some occ` gives such a row, as in (a).

- `declSound`: given `Wp.decl n = some d` and `B.resolve n = some occ`, (a) gives the row `r` with `viewRow d = r.row.toInfo`. `hS.rows hE r` is `RowReads` in `W.logical … r.cells [] .nil`. Move it to the check's cells and parameters with `rowReads_lift` (IB:8393 under the views; its two logical worlds need not share `ps` or flags) along the identity environment map and the table extension of the theory plan's T4′ (`hR.cellsLe`), with `hdecInj` trivial for the identity. The relation bridge turns `RowReads` of `r.row` into `RowReadsAsC` of `d`.
- `resolveSafe`: (a).
- `resolvesSafeFoot`: `hR.footIn` gives a safe-record row `r` named by the slot's name; `W.coord r.occ` is defined (`hC.dom`), so `B.resolve n = some r.occ` by T1.
- `spellingsAgree`, for `sp ∈ fixedSpellings`, by cases as the field is stated (MO:869-879). If `g.resolve sp = none` and `B.support sp = some occ`, (b) gives a safe-record row named `sp` and `hR.spellAll` contradicts `none`. If `g.resolve sp = some n` and `Wp.decl n = some d` with `d` safe: `hR.spellName` gives `decodeName … n = some sp`; `CFootprint.ofSpelling` and `hR.footIn` give a safe-record row `r` named `sp`; then `B.resolve n = some r.occ` (T1) and `B.support sp = some r.occ` by (b). If `d` is not safe and `B.support sp = some occ`: (b) gives a safe-record row `r` named `sp`, `hR.rowAt` at the slot `n` (which decodes to `sp`) makes `d` its row, which is safe, a contradiction. If `Wp.decl n = none` and `B.support sp = some occ`: (b) gives `r`, `hR.spellAll` gives a slot `n'` resolved by `g` for `sp`, so `n' = n` (`g.resolve` is a function), and `hR.rowAt` gives `Wp.decl n = some _`, a contradiction.
- `knownMatch`: `hR.known`.
- `nodesAgree`, `nodesAgreeInv`, `srcLevelsAgree`, `levelsAgree`: `hR.nodeEq`, `hR.srcLevel`, `hR.levelEval`.
- `ctorCoordKind`: (a) gives the row `r` with `r.occ = occ`; `hS.ctorKind` gives `r.row.kind = .ctor …`; `viewRow d = r.row.toInfo` gives `d.kind = .Constructor …`.
- `reservedBuiltins`, first four clauses (MO:890-905): each hypothesis `g.resolve sp = some n`, `Wp.decl n = some d`, `d.Safe` gives `B.support sp = some occ` by the safe case of `spellingsAgree` just proved; the matching clause of `hS.reserved c` is the conclusion verbatim. Fifth clause: `hStr`.
- `nativeSound`: `hNat`.
- `propProjMotiveOK`: `PropProjMotiveOKStable.to_propProjMotiveOK` (`layered/Layered/Check/FootprintRestrict.lean:429`) from `hS.propProj`.

No field uses anything about `Wp` beyond `hR`, `hNat`, `hStr`. In particular no field needs the physical world to contain only rows of the cut: later rows are unreachable from `K` and unresolved by `B`.

### What each check supplies

**Ordinary constant job** of record `q` with strict predecessor cut `h`, checked by a worker on forked terms `t₁` over the batch's environment snapshot `e₁` in the job's context `ctx`: `Wp := staticWorld t₁ e₁ ctx ctx.known`, `g := gOf ctx` (the map of `ctx.names`), `K := DeclInputNames Wp job.decl job.value`, cells those of `t₁` and of `e₁`'s name keys.
- `cellsLe`: every row of `h` was installed before `q`'s `declare`; cells only grow from an installation to the dispatch snapshot (no rollback intervenes: a rollback empties the queue), and the worker's fork extends the snapshot (`TermsExtend`, `src/LeapRefinement/EndStatement/Statement.lean:951`).
- `canon`: apply injectivity on the owner at dispatch, then transfer each key cell to the worker by EPS:2786–2789. The snapshot itself has an empty name-intern map (env.rs:354–374).
- `nodeEq`, `srcLevel`, `levelEval`: the definition of `staticWorld` (`layered/Layered/Check/CheckSoundness.lean:247`) and `staticWorld_levels_eval` (EPS:8754).
- `rowAt`: the snapshot holds every row present at dispatch, hence every row of `h`, with equal content (`EnvSnapshotCellsEq`, `Statement.lean:1001`); `staticWorld_decl_eq_rows` (EPS:8712).
- `footIn`: three facts. The names in the job's type and body are rows installed before its own row (`check_dependencies` at install, `parse.rs:1327-1339`; `dep_ok`, `layered/Layered/Check/NdjsonDeps.lean:1293`), and on an unpoisoned input the rows installed before `q`'s row are exactly the rows of `h`. Every row of `h` names only rows of `h` (constants: strictly earlier rows; block and recursor metadata: rows of the same record). Every spelling `g` resolves is a row of `h` (next item). The footprint is the closure of these under `CRowEdge` (`layered/Layered/Nbe/CTermNames.lean:35`), so it stays inside the rows of `h` although `e₁` holds later rows.
- `spellName`, `spellAll`: the job's context is `Context::new(generation, names)` with `names[i]` the value of `Input::spelling(SPELLINGS[i])` immediately before the job's row was inserted (`parse.rs:1363-1364`; `parse/views.rs:797-801, 804-818`), which is the slot whose text is the spelling exactly when a visible row of that exact name is installed. This is a fact about the job as stored, to be kept in the reachable invariant for every queued or dispatched job; it is not a fact about `inp.context`.
- `known`: `Context::new` sets `known := Known::resolved(names)` (`synthetic.rs:86-89`; `knownOK_of_context_new`, EPS:338).

**Inline quotient or block check** inside the `declare` that queued record `q`, on the input before the call, in the live context: `Wp` is the static world at `Context::LIVE` of that input (the layered theorems then pass to their engine worlds themselves), `g` its map (`resolve` is the name map, `synthetic.rs:100-108`). The input is unpoisoned (`declare` returned `Ok`), so its catalogue is exactly the rows of `h` (the session invariant's `InputCoupled.catalogue`): `rowAt` and `footIn` hold with no dependency argument. A live context may resolve a spelling to an interned name with no row; `spellName` is conditional on a row for that reason. The quotient kinds need no world agreement at all in this plan (their evidence is syntactic); this instance is for the inductive milestone.

**Query**, after its opening flush on the drained input, in the live context, for the settled cut: as the inline case, the catalogue is exactly the cut's rows; `K` is the names of the query term and its locals.

### Evidence from the checks

**`ConstEvidence`.** Fix a coupled `W` at `h`. From the job's check, `check_validated_metalean_sound` (`layered/Layered/Check/ParseSoundness.lean:723`) gives `DeclMetaleanSound Wp g job.decl job.value job.theorem` (:552). Apply it to `Lc W hE h … job.decl.params hnd false false` with `agrees_of_ready`. It yields a reading `ty'` of `job.decl.ty` in the check's cells through `B`, its `ExprProjTeleOK`, `ty' : sort lv` with `lv = 0` for a theorem, uniqueness of readings up to conversion, and the same for the body. Then:
1. `job.decl.ty = sig.ty` and `job.decl.params = sig.params` (`Signature::into_decl`, `declaration.rs:167-189`).
2. From the check's cells down to `q.before`: `exprDenotes_shrink` and `exprProjTeleOK_shrink` (`layered/Layered/Check/ArenaShrink.lean:24, 66`) for the node cells, and for the table the theory plan's T4″: a reading through `W.chk index h c` of a tree that lies inside `q.before` (its node, level and key slots are occupied there: `DeclHandlesLive` of the `declare` event, `src/LeapRefinement/EndStatement/Calls.lean:589`, and child-before-parent order of the three arenas) is a reading through `W.chk index h q.before`.
3. From `chk` to `pub`: the theory plan's T5, T6.
4. Coherence at `q.before`: any other `pub` reading there goes to `chk` (T5), up to the check's cells (`reads_map` along T4′) and into the uniqueness clause of `DeclMetaleanSound`.

**`QueryEvidence`.** For a coupled `W` at the settled cut, `whnf_under_sound`, `infer_under_sound` (`layered/Layered/Check/QueryRead.lean:574, 775`) and `is_def_eq_under_sound` (`layered/Layered/Check/Query.lean:1239`) each conclude, for every `L` with `WorldAgreesC (engineWorld ck'.en) g K L`, `L.ps = params`, `L.unsafe_ = false`, the reading and typing statements of `QueryPost`'s matching arm with `L.nodes`, `L.B`. Instantiate `L := Lc W …` at the returned checker's cells with `agrees_of_ready` (query instance), and move the operand readings between `obs.before` and those cells as in steps 2 to 4. The antecedents of `QueryPost` (`SafeScopedExpr`, `PeelTeleDenotes`, `LocalTeleWF`) are stated on `pub` at `obs.before`; they go to `chk` by T5 and up by `reads_map`.

### Strings

`StringAt` is the fifth clause of `reservedBuiltins` in its conditional form: if the physical string schema holds of `Wp` (the predicate the changed `Derives.stringIO` takes as premise), then for every `ofL` with `litC … `String.ofList [] = some ofL` there are `strT`, `A` with `litC … `String [] = some strT` and `ofL : A → strT`. Proof from the theory plan's `string_canon`: the schema's ten slots are fixed spellings, so by `known`, `spellName` and `footIn` their safe physical rows are rows of `h`, with the same row views by `rowAt` and the same cells (the check reads `c`); that is the pure schema of the cut at `c`.


## Dependency closure behind `footIn`

`Ready.footIn` for a worker's check is produced from a closure property of the cut's rows and four physical facts about the check. The closure property is pure.

```lean
/-- The name slots a row mentions, read in `c`: the constants and projection owners of its type; of its body when it is a definition; of each rule's right-hand side, and each rule's constructor, when it is a recursor; its parent, constructor list and block list when it is a former, constructor or recursor. -/
def RowView.mentions (c : Cells H) (r : RowView H) (s : H) : Prop := …

/-- Every node slot reachable from the row's type, body and rule slots is occupied in `c`. -/
def RowView.treeIn (c : Cells H) (r : RowView H) : Prop := …

/-- Every row's terms lie in its own cells and mention only names of rows of the cut. -/
def RowsClosed (h : Cut H) : Prop :=
  ∀ r ∈ h.rows index, r.row.treeIn index r.cells ∧
    ∀ s, r.row.mentions index r.cells s → ∃ r' ∈ h.rows index, decodeName index r.cells s = some r'.name
```

`mentions` is `CRowEdge` (`layered/Layered/Nbe/CTermNames.lean:35-60`) with the physical row replaced by the row view and `W.node` by `c.node`, without the safety condition on a definition's body (a superset). `treeIn` is the closure of the three term slots under the children of `NodeView`.

**Lemma (`footIn_of_closed`).** Assume `RowsClosed h`, `hR.cellsLe`, `hR.canon`, `hR.nodeEq` and:
- (all rows) every row of `h`, safe or flagged, is the physical row at the slot naming it: `∀ r ∈ h.rows, ∀ s, decodeName c s = some r.name → ∃ d, Wp.decl s = some d ∧ viewRow d = r.row.toInfo`;
- (keys) `∀ n, K n → (∃ d, Wp.decl n = some d) → ∃ r ∈ h.rows, decodeName c n = some r.name`;
- (spellings) `∀ sp n, g.resolve sp = some n → (∃ d, Wp.decl n = some d) → ∃ r ∈ h.rows, decodeName c n = some r.name`.
Then `footIn`. Proof: show by induction on `CFootprint Wp g K n` that a physical row at `n` is a row of `h`: `Wp.decl n = some d → ∃ r ∈ h.rows, decodeName c n = some r.name ∧ viewRow d = r.row.toInfo`. `ofKey` and `ofSpelling` are (keys) and (spellings) followed by (all rows) and functionality of `Wp.decl`. `step`: every constructor of `CRowEdge Wp n m` has a physical row `dₙ` at `n`; the induction hypothesis makes it the row `r` of `h`; the edge says `m` is mentioned by `dₙ` read in the check's cells, and since `r`'s terms lie in `r.cells` (`treeIn`) and `CellsLe r.cells c`, the same cells are read, so `m` is mentioned by `r.row` in `r.cells`; `RowsClosed` gives a row `r'` of `h` with `decodeName r.cells m = some r'.name`, the theory plan's T3 gives the same in `c`, and (all rows) identifies a physical row at `m`, if there is one, with `r'`. Finally, for a safe physical row the row of `h` it equals is safe, and a safe row belongs to a safe record (`RecordShape`'s flagged case), which is `footIn`.

**Where the inputs come from.**
- `RowsClosed` is maintained along the cut, one record at a time; a later row never invalidates an earlier one. Safe constant: `check_dependencies` on its type and body at install (`parse.rs:1319-1340`) succeeds only if every constant and projection owner named is declared (`dep_ok`, `layered/Layered/Check/NdjsonDeps.lean:1293`, under the memo invariant `DepClosed`, :1281; the memo is undone on rollback, `parse.rs:1883-1887`), and on an unpoisoned input the declared rows at that moment are the rows of the cut so far. Flagged constant or mutual block: `check_uninterpreted_expr` (`parse.rs:1530-1600`) requires every constant and projection owner to be a member of the block or a declared row (`get_dependency`). Quotient: its signature mentions only `Quot`, `Quot.mk`, `Eq`, each required to be a declared row before use (`quotient.rs:60-90`); the type row mentions none. Block rows (formers, constructors, generated recursors): from the inductive milestone, with `BlockArm`.
- (all rows): the session invariant's catalogue on an unpoisoned input, carried to the dispatch snapshot (`EnvSnapshotCellsEq`).
- (keys) for `K = DeclInputNames`: the job's own `check_dependencies`, as for `RowsClosed` of its row, at the cut before its row.
- (spellings): the stored job context resolves a spelling only to a row installed before the job's row (`Input::spelling`, `parse/views.rs:797-801`: the name must be a declared, visible row).

## Reserved names of constant records (`ConstNameOK`)

`ConstNameOK` follows from the job's successful check, which begins with `builtins::validate` (`check_validated_ok`, `layered/Layered/Check/ParseSoundness.lean:497`).

**Lemma (`validate_kind_of_name`).** If `builtins.validate t env ctx d = ok (.Ok (), t')` and the text of `d.name` is `nm`: (i) if `nm ∈ quotientNames` (`layered/Layered/Builtins/Validate.lean:25-27`) then `d.kind = .Quot _`; (ii) if `nm` is one of `Eq`, `Nat`, `Nat.zero`, `Nat.succ`, `Bool`, `Bool.false`, `Bool.true` then `d.kind` is an `Inductive` or a `Constructor`. Proof: unfold `builtins.validate` as in `validate_reserved_safe` (Validate.lean:83-140) down to the test on the shape. (i) A quotient name has no reserved shape (`reserved_shape` is a chain of string comparisons, none a quotient name), so the `else` branch at `builtins.rs:77-83` is taken, which returns `Ok` only for `Kind::Quot`. (ii) For these seven names `reserved_shape` returns an `Inductive` or `Constructor` shape (`builtins.rs:163-184`; by the comparison chain, as in `reserved_shape_axiom_name`, `layered/Layered/Check/InstallFrame.lean:345`), and the match at `builtins.rs:88-116` returns an error unless the kind is the shape's.

A constant job has kind `Axiom`, `Definition` or `Opaque`, so its name's text is none of the eleven. The record's submitted name is the row's (`into_decl`), its text at the check is its text before the call (name cells only grow), and each of the eleven is a dotted spelling whose display text determines the structural name (`a_spelling_displays_one_structural_name`, `synthetic.rs:124-131`; `NameTablesOK`'s key display), which gives the statement on `NameDenotes q.before.key`.

## Outstanding proof checks before signature

The complete reachable-invariant preservation argument, checker readiness for all safe constants including the four reserved axioms, quotient evidence, the source of the query judgments, and relocation of the full signed predicates are still under review. The dependency on the diagnostic equations includes a separate in-house proof about the imported error. The paper does not authorize implementation.
