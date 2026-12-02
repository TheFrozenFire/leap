# NDJSON Entry Soundness (M5)

`Input::read` (`parse.rs:488-492`, `read_inner` `515-603`) checks a `lean4export` NDJSON stream into an input. M5 proves that a successful `read` takes an input coupled to a checked world to an input coupled to a later checked world by a declaration stream of set-supported steps, so that the M1 headlines (`m1_entry_stream_sound`, `…_classical_model_exists`, `…_consistent` in `Layered/Check/EntryPointsSoundness.lean`) hold for traces mixing typed-API calls and NDJSON reads. Line references are to the pinned extraction (`generated/Kernel/Funs.lean`, Rust at `9f5a5d8b4d`).

## The entry

`read` refuses on a failed transaction, runs `read_inner` and passes its result to `transaction_result`, which sets `transaction_failed` on an error. `read_inner` reserves capacity, runs `ingest::lines` over the stream with a closure whose state is `(lines, Input, Document)` (`Types.lean:3552`), rejects an empty stream (`"missing metadata"`), releases the ingest scratch tables, and flushes. The closure (`parse.rs:528-548`, `Funs.lean:104058`) handles line `n` of the stream:

1. For `n > 1`, `fast_line` (`parse.rs:649-744`, `Funs.lean:102779`) commits an application, binder, constant or name line of the common layouts directly: index-map lookups and `Terms::import_compound` (`term.rs:197-207`) or `import_node` (`term.rs:187-193`).
2. Otherwise, for `n > 1` and no mutual block in progress, `fast_declaration` (`parse.rs:1562-1614`) reads a theorem or safe definition of the common layout, and the closure calls `declaration` (`parse.rs:1179-1181`) on it, without a checkpoint.
3. Otherwise `general_line` (`parse.rs:606-619`) decodes the line. Line 1 goes to `metadata` (`parse.rs:148-168`), which only validates. Every other line goes to `commit` (`parse.rs:620-624`): `transaction_ready`, `commit_inner`, `transaction_result`. `commit_inner` (`parse.rs:625-632`) commits name, universe and expression records through `commit_term` (`name_record`, `level_record`, `expr_record`, `parse.rs:928-1018`), and for any other record takes `cp = t.checkpoint()`, runs `record` (`parse.rs:1021-1053`) and rewinds the terms to `cp`.

`record` checks that the value is a one-key object and that no mutual block is interrupted, then dispatches:

- `inductive` to `inductive::add` (`inductive.rs:474-482`) and `finish_package`;
- `quot` to `quotient::add` (`quotient.rs:9-15`) and `finish_package`;
- `axiom`, `def`, `opaque`, `thm` to `constant` (`parse.rs:1065-1131`). It builds the declaration with `base_decl` (`parse.rs:464-484`) and installs it with `declaration`. An unsafe or partial definition with a multi-member `all` list, or any definition while a block is open, goes to `clique_member`, which declares the block with `mutual_definition_block` (`declaration.rs:296`) when its last member arrives.

## Headline

`EntryTrace` is `M1EntryTrace` with one more step, `read`. Its Rust transition is `read inst inp input size = Result.ok (.Ok (), inp')`, and it carries a `DeclStream S₀ S₁` with `AllStepOK (StepOK Entry.SetSupported)` and the coupling `M1InputCoupled` at both ends. `entry_stream_sound`, `entry_stream_classical_model_exists` and `entry_stream_consistent` are the M1 headlines for `EntryTrace`, proved by the same compilation to `DeclStream`. The step builder is the M5 theorem:

`read_sound`: given the shell laws and the line law below, an input satisfying the M1 invariants (`StoreOK`, `LevelArenaWF`, `InstOK`, `EnvOK`, the free-meta hypothesis, `Known.new`, `NatReservedOK`, `PinD2StringFallback`), the ingest-table invariant, and `M1InputCoupled inp S₀` with `WorldAgreesC`, a successful `read` that meets the pin restriction gives `S₁`, a `DeclStream S₀ S₁` with all steps set-supported, `M1InputCoupled inp' S₁`, `WorldAgreesC` at `S₁`, and the M1 invariants and ingest-table invariant at `inp'`.

`read_and_check` (`drop_ingest = true`) has the same proof: `release_ingest_tables` (`parse.rs:503-514`) only empties the index maps and hint tables and drops the environment's interning tables, which carry no invariant.

## The line law

`ingest::lines` is external in the extraction (`FunsExternal.lean:1006-1022`). Its contract joins the shell laws of `InHouseShellOps` (`EndStatement/Statement.lean:998`):

`ingestLinesLaw`: if `ingest.linesT0read_innerclosure inst inst input s₀ = Result.ok (.Ok (), c, c₁, c₂)`, there are states `s₀, …, s_k` and slices `ℓ₁, …, ℓ_k` such that each `call_mut s_{j-1} (j, ℓ_j)` returns `(.Ok len_j, s_j, …)`, the line numbers are `1, …, k`, and `c.1 = s_k.1`, `c₁.2 = s_k.2`, `c₂.2.2 = s_k.2.2`.

This is what `ingest.rs:363-397` does on success: it calls `consume` on consecutive lines numbered from 1 and stops at the first error. The law says nothing about which bytes the lines hold, and the proof needs nothing about them: every closure call is sound on any input.

## The ingest-table invariant

`base_decl` takes its handles from the index maps, where the typed path validates them in `into_decl` (`declaration.rs:167-190`). `IngestTablesOK inp` says that every value of `inp.names` is a name handle of `inp.env`, every value of `inp.levels` a level handle of `inp.t.u.levels`, and every value of `inp.exprs` a node handle of `inp.t.scope.nodes` that decodes. The builders keep it by inserting the handle they just made. Declarations, packages and flushes keep it because they only extend the arenas and the name table. The commit rewind keeps it because the maps only change in `commit_term`, before the checkpoint. `visible_constant` maps a name handle to a name handle.

## Steps

**Builders.** `name_record` is `env.str_name` or `env.num_name` plus a map insert, as `str_name` and `num_name` are. `level_record` is `t.succ` or `t.level`, as `level` is; a `Param` name comes from the name map instead of `level`'s handle assertion. `expr_record` and `fast_line` build nodes with `import_node`, which is `Storage.node` with sharing only for leaves (`scope_backend.rs:485-495`), and `import_compound`, which appends a compound node with `Meta.combine` of its children's metadata and no local (`scope_backend.rs:468-473`). The builder theorems follow `input_node_sound`, with `storage_node_spec` (generic in the sharing flag) for `import_node`. `import_compound` needs one new lemma: the appended metadata is the metadata `Storage.node` would compute, so `StoreOK` holds and the free-meta hypothesis is kept. `MData` only aliases an index. Builders write no rows, so their logical step is the identity on the environment and `worldAgreesC_of_builder_step` gives the coupling.

**Declarations.** `constant`, and `fast_declaration` followed by `declaration`, call `install` (`parse.rs:1187-1280`) as the typed path does, with `base_decl` in place of `into_decl`. `IngestTablesOK` gives what `into_decl`'s handle checks give, and `base_decl` rejects duplicate universe parameters as `into_decl` does. `fast_declaration` presets a theorem's `identity`, which `install` otherwise fills in, and identities serve only redeclaration checks. So these steps reuse the install-level lemmas under the typed `declare` builders (EntryPoints Task 5B) unchanged, generic in the theorem and fingerprint flags.

**Mutual definitions.** `clique_member` collects records into the input's `clique` and calls the typed path's `mutual_definition_block` on the complete block. Until then the record only changes `clique`, which no invariant reads. `record` refuses any non-`def` record while `clique` is set.

**Quotients.** `quotient::add` is `base_decl` with `Kind::Quot` followed by `quotient::declare`, the typed path's function. `quotient_declare_sound`, `quotient_declare_metalean_sound` and `finish_package_ok` apply unchanged.

**Inductive blocks.** `inductive::add` reads types, constructors and recursors with `base_decl` and `uint`/`flag`/`constant_names` in place of `into_decl` and typed fields, then runs `block_header`, `ordered_ctors` and `check_block` with `BlockRecords::Export(recs)`. `check_block` shares everything up to `generate_nested` with the typed path (`check_block_front`, the generated package and its admission in `InductiveEndToEnd`). The Export branch adds three things:

- *Recursion metadata*: the supplied `isRec`/`isReflexive` flags must equal the computed ones. This is a pure check.
- *Supplied recursors* (`verify_recs`, `inductive.rs:1878-1900`): each supplied recursor names a generated one. Its metadata equals the generated recursor's, its universe parameters have the same count, and its type and rule right-hand sides, instantiated at the generated parameter levels (`param_levels` of the generated names), are `same_term` (`inductive.rs:120-145`) to the generated ones. When the parameter lists differ, `params_within` restricts the supplied terms to their own parameters. `declare_supplied` installs the supplied row with the generated recursor's `induct`. New lemma: if `t` mentions only the parameters `ps` and `instantiate_levels t ps (param_levels ps')` is `same_term` to `t'`, then readings of `t` under `ps` are readings of `t'` under `ps'` (universe parameters are positional in `Metalean`). So the installed row reads as the generated recursor. For equal parameter lists the instantiation is the identity and `same_term` alone gives this, since the generated term mentions only the generated parameters.
- *Omitted recursors*: generated recursors the stream leaves out are removed from the declaration map (`verify_recs_loop1_journaled` frames this). `reject_omitted_reductions` ensures no supplied rule mentions them, which keeps installed terms closed over declared constants. Their names stay reserved (`Environment::recursor_family`), so no later row takes them. The logical block still contains them; a constant with no Rust row is never read.

**Commit and rewind; pin restriction.** At the pin, `commit_inner` rewinds both arenas after a record (`term.rs:174-180` rewinds nodes and levels). `install_inductive_metadata` (`inductive.rs:2937-2971`) stores the block's `result` and `index` levels in the inductive rows. These are interned during the record and can lie above the checkpoint. The rewind then cuts them, and the rows hold dangling level handles. This is a pin-level defect: later Rust keeps the levels and rewinds only the nodes, asserting that no row the record wrote names a discarded handle. M5 states it as an explicit restriction, discharged by the re-pin and not worked around:

`KeptRows`: for each line that `commit_inner` hands to `record` at input `inp₁` with checkpoint `cp`, every row of the resulting environment that differs from `inp₁.env`'s, and every queued job it added, names only nodes below `cp.1` and levels below `cp.2`.

Under `KeptRows`, the rewind lemma of `Transaction.lean` (`Terms::rewind` to the mark of a prefix) restores the term-store invariants, and `EnvOK` transfers to the rewound terms because no row names a cut handle. `KeptRows` is a premise of `read_sound` stated over the closure states of `ingestLinesLaw`, so it constrains only the run at hand. It holds for every stream whose records intern no new level in a row they write. After the re-pin it is the Rust assertion, and the premise goes away.

**Errors.** `read` is claimed only on `.Ok`. Every error passes through `transaction_result`, which sets `transaction_failed`. Every later entry then refuses until a rollback, which `Transaction.lean` covers. An error in `read_inner` may first settle a full batch (`submit`, `finish`); those settlements are framed by the existing batch theorems, as for M1 refusals.

**Flush.** `read_inner` ends with `flush`; `flush_ok` and `finish_batch_metalean_sound` settle the queued declarations and give their logical steps.

## Reuse

- `ParseSoundness`: batch settlement, `DeclStreamStep`, `CheckedWorld`, the stream lemmas.
- `EntryPointsSoundness`: builder framing (`input_*_sound`, `worldAgreesC_of_builder_step`), `finish_package_ok`, `flush_ok`, `M1InputCoupled`. This file is used, not edited, until Task 5B lands, and M5 lives in a new module `Layered/Check/NdjsonSoundness.lean`.
- `QuotientDeclareSound`, `CheckSoundness.quotient_declare_metalean_sound`: quotient records unchanged.
- `CheckBlock`, `CheckBlockNested`, `InductiveEndToEnd`: the shared front of `check_block` and the generated package's admission. M5 adds the Export branch and the renaming lemma.
- `Transaction.lean`: `Terms::rewind`, `transaction_ready` and `transaction_result`.

## Not covered

`parse/trusted.rs` and `parse/trusted/plan.rs` read trusted flat images, a separate entry point. Index statistics (`KERNEL_INDEX_STATS`) only print.

## Proof order

1. `IngestTablesOK` and the builder records, including `import_node` and `import_compound`.
2. `record`'s dispatch, `constant`, `clique_member` and `quotient::add`, over the install-level lemmas.
3. The Export branch of `check_block`: recursion flags, `verify_recs` with the renaming lemma, `declare_supplied`, omitted recursors.
4. `commit_inner` under `KeptRows`, the closure step, `ingestLinesLaw` and `read_sound`.
5. `EntryTrace` and the three headlines.
