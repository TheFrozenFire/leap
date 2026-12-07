# Stateful layer: milestone 1c, soundness of an inductive block

This file is the paper plan of milestone 1c of the [stateful layer plan](stateful-layer-plan.md): the inductive-block arm of the model's soundness. It is theory only. It speaks of a well-formed environment of the calculus, an abstract list of rows, and judgments; it does not mention the Rust state, handles or caches.

The text has not been compiled. Lean references are to the proof trunk `4a07cef17c`: `M/` is `kernel/verification/metalean/Metalean/`, `L/` is `kernel/verification/refinement/layered/Layered/`, `T/` is `kernel/verification/refinement/theory/SessionTheory/`. Rust references are to `kernel/src` at `f7b82d7bdb` unless a line says otherwise. "IT n" is section n of the signed [inductive theory plan](inductive-theory.md), whose Rust references are at `574a24aeff`. Each claim is marked *read* (file and line read for this plan), *measured* (a command), *signed* (taken from the signed plan without re-reading its sources) or *inferred*. The statements are over the calculus and abstract rows and do not depend on a kernel revision. The Rust lines are evidence for what the block's checks are; the three that the support half rests on (`group_order`, `has_own_prefix`, `replace_uncached`) are to be read again at whatever kernel the proof is finally stamped against.

**Status: co-signed by Fable and Astra.** Fable authored. Astra read the file in full against `M/Typing/NestedSupported.lean`, the zero-level model and checker files, `L/Check/NestedSetSupported.lean` and the nested stage of `inductive.rs`, and supplied parts 1 and 2 of 0.3, the analysis of part 3 and the location of the uniform-occurrence test. The signature covers the statements, the split into two theorems, sections 3 and 4, and the account in 0.3 of what is open. It does not turn the sketches of section 5 into proofs: N4's last two items and N5 remain stated only, as 0.4 says.

## 0. What is settled and what is not

### 0.1 The arm has two halves

For a block the model accepts, soundness needs two facts about the positional block `I` that the rows denote over the predecessor environment `E₀`.

1. **Well-formedness:** `InductiveBlockWF E₀ I`, with the rows bound to the heads of `E₀.snoc (.inductive I)` and the installed recursor rules typed and equal to the calculus's computation rule. This is what `EnvWF` asks of an inductive entry and nothing more (`EntryWF.inductive`, `M/Typing/Env/Defs.lean:41-43`; *read*).
2. **Model support:** `Entry.SetSupported E₀ (.inductive I)` (`M/SetSemantics/Consistency/Extension.lean:67-69`; *read*), which is `I.SetSmall E₀` for a block without nested occurrences and `I.NestedSupported₀ E₀` for a nested one.

The second half is not optional. `InductiveBlockWF` has no positivity condition and no bound on field universes (`M/Typing/Defs.lean:774-845`; *read*: `FieldWF` is "no `I.LevelOK` bound"), so a well-formed environment can be inconsistent. The calculus's consistency theorem takes support at every entry as a hypothesis (`Con`, `M/SetSemantics/Consistency/Main.lean:52-60`; *read*). So `K_consistent` of milestone 1a says something only if `Sound` carries support for every checked block. Under the signed end statement the same support is a hypothesis the caller supplies (`KernelConsistentStmt`, `EndStatement/Statement.lean:1173-1182`; *read*), and the layered trunk's audited claims derive it from the run (`m1_entry_stream_sound`, `audit/ReleaseAudit/Claims.lean:31-40`; *read*). This plan therefore proves both halves, and states them as separate theorems so that the first does not wait on the second.

### 0.2 Settled

- **Well-formedness, for flat and nested blocks in every universe.** No clause of `InductiveBlockWF` depends on whether the block's level can be zero. The only level condition of a nested sort is `AuxSortWF.relevance`, which follows from the kernel's equality test of the container's level with the block's (`check_container_levels`, `inductive.rs:2781-2808`; *read*). The paper proof is the signed plan, IT 1 to 11, down to named lemmas. Section 3 below re-cuts its statement to the abstract interface and lists what changes.
- **Support for a flat block.** Three short lemmas from the same evidence (section 4).
- **The set model itself**, for nested blocks at positive level and at level zero: `Env.Model.addNestedInductive` takes `NestedSupported₀` (`M/SetSemantics/Consistency/NestedModel.lean:3090`, used at `Extension.lean:108`; *read*; no `sorry` in `M/SetSemantics` or `M/Typing/NestedSupported.lean`, *measured* by grep).

### 0.3 Not settled: support for a nested block whose level can be zero

**The open question.** For a nested block whose level is zero at some valuation (a block in `Prop`, or at `Sort u`, `Sort (imax u v)` and the like), `NestedSupported₀` asks for `NestedZeroGraph` (`M/Typing/NestedSupported.lean:626-677`, required by `:692-697`; *read*). Its content is: the table of container states is injective; there is a rank on the states such that every ordinary-child edge out of a primary member of a state's family goes to a lower state, and every edge out of an auxiliary member of the family is either matched by an induction-hypothesis slot of that earlier container or goes to a lower state; and every induction-hypothesis slot of the new block matches a child or a native recursive field of its container state. *Does every zero-capable nested block the kernel accepts have such a rank?*

**Why it is open.** Nothing proves that a rank exists.
- The Lean value kernel searches for one by peeling and declines the block when the search fails (`computeZeroRanks`, `verifyZeroRanks`, `M/Checker/Value/Check.lean:1526-1563`, `:1612-1618`; *read*). Its soundness theorem covers only blocks where the search succeeds.
- The layered bridge from the Rust derives support only at positive level and says so (`nested_block_admit_and_setSupported`, `L/Check/NestedSetSupported.lean:446`, header `:21-27`; *read*).
- The kernel does enforce an order, but a different one. `group_order` (`inductive.rs:2375-2470`, called for every block at `:3078`; *read*) orders the groups whose container is not itself nested, so that each comes after every other such group that its auxiliaries' constructors mention, and refuses the block when there is a cycle. It also refuses a container parameter that applies a member of the container's mutual block to a proper prefix of its own parameters (`has_own_prefix`, `:2352-2369`, `:2395`, `:2466`). Groups of nested containers are exempt, as sources and as targets (`:2407-2409`, `:2420`).

**The gap between the kernel's order and the rank had three parts. Two are closed.**
1. *Injectivity: closed, by the choice of the table.* The registry itself is not injective as a table of states. The kernel compares universe levels in an occurrence by their structure, so `max u v` and `max v u` give two registry entries (`same_level`, `nested_key.rs:5-21`; test `nested_keys_compare_levels_by_structure`, `inductive.rs:4339-4352`; *read*), while the calculus's levels are a quotient and the two entries are one state. The certificate does not ask the map from auxiliary sorts to states to be injective (`graph`, `M/Typing/NestedSupported.lean:692-697`; *read*), and the slot clause compares states through that map (`NestedIhChild`, `:573-576`; *read*). So the table is the list of distinct states (N3), and injectivity holds by construction. Found by the second reviewer.
2. *Mention against child target: closed for edges between different groups.* A child of a state is a recursive exit of the expanded auxiliary constructor, and the exit's target is a private family that no declaration of the predecessor mentions. The walk reaches it from the written field by head exposure (β, ζ, δ at predecessor definitions; IT, "Scope"), and none of these steps creates a constant that is in neither the term nor a predecessor definition. So the target's auxiliary occurs in the replaced constructor type, which is the kernel's mention edge (`child_is_mentioned`, section 5). The argument is on the walk, which is syntax in `BlockLayout`, and not on the conversion judgment. The kernel skips an edge inside one group (`to != from`, `inductive.rs:2419`; *read*), so an edge between two members of one container's mutual block, or from a member to itself, is not covered and joins part 3.
3. *Nested containers and edges inside a group: open.* The rank must order every state. The kernel orders only groups of ordinary containers and only across groups. Not constrained by the kernel: an edge from any group into a state of a nested container; an unmatched edge out of an auxiliary member of a nested container's family; an ordinary-child edge between members of one group. For the last, the kernel's own-prefix refusal removes the case where a parameter is a member of the container's block applied to a proper prefix of the parameters, and nothing removes a parameter that only reduces to one.

**What I expect, and what would refute it.** I expect a rank to exist for every accepted block: an unmatched edge leaves the family of an earlier container through a field that container's own declaration did not treat as recursive, so its target is built from the container's parameters alone, and a cycle would need a parameter to contain the state it is a parameter of. That is an argument about finite terms, not a proof, and the kernel's own-prefix refusal shows that partial applications of mutual members already defeat the naive version of it. A counterexample would be an accepted zero-capable block with two states, at least one of a nested container, each reachable from the other by unmatched edges. The kernel's own test of the refusal builds its cycle from an ill-typed block and says so (`untyped_cycle_through_containers_is_rejected`, `inductive.rs:4563-4578`; *read*), which fits the expectation and proves nothing. For cycles among ordinary containers and across groups, the kernel's order settles the matter by part 2. The case that needs a new idea is a cycle through a nested container: its group is exempt from the kernel's order because it legitimately mentions its own family in a cycle, and the rank excuses exactly the matched edges of that cycle and no others.

**Why a proof is not at hand** (the second reviewer's analysis; *inferred*). Every unmatched edge specializes a field that was typed before its container existed, at the state's parameters, and converts the result to a product ending in the target state. The type-level language is predicative, since a family into `Prop` lives in a universe above `Prop`, so an unmatched cycle among well-typed states should contradict strong normalization of the extended environment. The calculus has no normalization theorem. Its set model cannot stand in for one at level zero, because every proposition denotes a subset of a one-element set and the model's ranks do not separate one state from another. Every container of a zero-capable block is itself zero-capable, by the level equality the kernel checks, so the whole graph sits at level zero.

**What depends on the answer, and the choice it leaves.** Nothing in the well-formedness theorem depends on it. Until a proof or a counterexample is found there are two ways to state the support theorem, and the choice is Gregor's.
- *(a) Keep the rank as a premise.* `block_supported` takes `RankEv` for a zero-capable nested block, as written in section 1. The kernel is unchanged. The consistency corollary then reaches such a block only when a rank is exhibited for it; that is a stated limit on what the corollary covers, not on what the kernel accepts. The Lean value kernel has the same limit today.
- *(b) Have the kernel compute the rank.* A peeling pass over the unmatched edges of a zero-capable nested block, refusing the block when it does not finish, as `computeZeroRanks` and `verifyZeroRanks` do. The premise is then discharged by the kernel's own check. This is a new refusal. If the expectation above is right it refuses nothing that is well typed, but that is the open question itself, so until it is proved (b) is a possible limit on acceptance, and its cost has to be measured like any other change to the kernel.

### 0.4 Not yet at transcription depth

Support for a nested block at positive level has no open mathematics that I know of, but its derivation from the block's checks is new: the layered bridge takes the per-state certificates as hypotheses (`nestedStateValid₀_of_famAx`, `L/Check/NestedSetSupported.lean:259-300`; *read*) and nothing derives them from the evidence. Section 5 gives the chain of lemmas with a proof sketch for each. Two of them (N4 and N5) are stated but not yet argued step by step.

## 1. The interface: a judgment over an abstract row list

The arm is stated against four objects that milestone 1a defines. It uses nothing else of `K`, so it is the same theorem whether the model's checks are judgments or the results of an evaluator.

| From 1a | What 1c uses of it |
|---|---|
| `Term`, `Row`, `BlockDecl` | Abstract trees over structural names; a row (name, universe parameters, type, kind, flags); a block as submitted (universe parameters, parameter count, formers and constructors with their types, the safety flag). |
| `Roles ζ` | A finite map from row names to the head and role the row has in an environment of signature `ζ` (a former, a constructor, a recursor of an inductive head; a constant; a quotient member). |
| `Reads E ρ Γ t e` | The tree `t` reads as the expression `e` of `E` in context `Γ` through the roles `ρ`. It is `ExprDenotes` (`EndStatement/Syntax.lean:613-676`) with cells replaced by the tree itself. |
| `RowsDenote E ρ rows` | Every row is bound by `ρ`, its type has a typed reading, and its head term is typed at that reading; a constructor row and a recursor row also carry the clauses of IT 11, items 1 and 6 (field exchange, rules, projection motives). |

```lean
/-- A predecessor: a well-formed environment and the rows that denote it. -/
structure Pred where
  ζ : Sigs
  E : Env ζ
  wf : EnvWF E
  rows : List Row
  ρ : Roles ζ
  denotes : RowsDenote E ρ rows

/-- The layout of an accepted block: which rows it installs. Syntax only. -/
def BlockLayout (rows₀ : List Row) (b : BlockDecl) (reg : Registry) (rs : List Row) : Prop

/-- The block's checks, as judgments in the three worlds of IT 2 over one predecessor. -/
structure BlockEv (P : Pred) (b : BlockDecl) (reg : Registry) : Type

theorem block_wf (P : Pred) {b reg rs} (hlay : BlockLayout P.rows b reg rs) (ev : BlockEv P b reg) :
    ∃ (ι : IndSig) (I : Inductive P.ζ ι) (ρ' : Roles (P.ζ.snoc (.inductive ι))),
      InductiveBlockWF P.E I ∧
      RolesExtend P.ρ ρ' rs ∧                                -- old names keep their roles, mapped; the new rows are bound at `.here`
      RowsDenote (P.E.snoc (.inductive I)) ρ' (P.rows ++ rs) ∧
      NoNewAxiom rs

theorem block_supported (P : Pred) {b reg rs} (hlay : BlockLayout P.rows b reg rs) (ev : BlockEv P b reg)
    (hrank : reg ≠ [] → ZeroCapable b → RankEv P b reg) :   -- section 0.3; to be discharged or kept
    Entry.SetSupported P.E (.inductive (blockOf P b reg ev))
```

`blockOf` is the block of IT 7.1, a function of the evidence. `block_wf` is used at every denoting predecessor: the model's `Checks` for a block is `∀ P, P.rows = (the rows before the block) → Nonempty (BlockEv P b reg)`, which is the form "stated for every well-formed environment the entries before the declaration denote" of the plan's section 3.2.

**`BlockLayout`** is the inductive interface's syntactic data on abstract trees: the registry as a run of the discovery relation with its level copy and its occurrence guards (`AuxDiscoverySpec`, IT 8), the replacement relation between the original and the expanded constructor trees, the field walks with their exits, the output of `GenerateViews` (`T/Inductive/Generate.lean:66`) for the recursor types and rule right-hand sides compared up to `TreesAtLevelsEq`, the names and order of the rows (formers, constructors, recursors; auxiliary members are not rows), and the flags. It has no judgment in it.

**`BlockEv`** is the typed evidence of IT 12, which is Metalean data and judgments only and exists on the trunk as structures (`FormerEv`, `EntryEv`, `ExitEv`, `CtorEv`, `PubCtorEv`, `T/Inductive/Evidence.lean:25-140`; *read* as declarations), each expression tied to the tree it reads by `Reads` in place of the session interface's cells. Section 2 lists its items.

## 2. The block's checks as judgments

Each row is one item of `BlockEv`, with the stage of `check_block` that establishes it and the world of IT 2 it is a judgment of. Stage references are *signed* (IT 6, at `574a24aeff`) except where a line at `f7b82d7bdb` is given.

| Item | Judgment | World | Kernel stage |
|---|---|---|---|
| Formers (`FormerEv`) | each written former type typed; convertible to `(params ++ indices s).pi (.sort level)`; `TeleWF` of the parameter and index telescopes | predecessor | former phase, IT 6.1 |
| Auxiliary formers | the same for each registry entry's former; the container's level at the entry's universes equals `level` | predecessor | `check_formers_and_domains`, `check_container_levels` (`inductive.rs:2781-2808`, *read*), IT 6.3 |
| Occurrences (`EntryEv`) | each saved nested occurrence, the container applied to its parameter readings, typed | public family-axiom world | `check_occurrences` (`inductive.rs:2520`, called at `:3104`; *read* as header and call), IT 6.2 |
| Public constructors (`PubCtorEv`) | each original constructor type typed | public family-axiom world | `check_original_ctors` (`inductive.rs:3102`, *read* as call), IT 6.2 |
| Expanded constructors (`CtorEv`, `ExitEv`) | per field: typed at a sort `u g` with `level = 0 ∨ u g ≤ level`; converted to a clean type (ordinary exit) or to `(Δ g).pi (F (t g) P (κ g))` with `TeleWF` of `Δ g` (recursive exit); the return application typed | expanded family-axiom world | constructor phase of the auxiliary block, IT 6.4 |
| Elimination | the choice, with the per-field disjunction in the one-constructor case | syntactic | IT 6.5 |
| Generation | installed recursor types and rules equal `GenerateViews`' output | syntactic, in `BlockLayout` | IT 6.5 |
| Reserved names | the canonical shapes for a block named as one | syntactic | `builtins::validate`, IT 6.6 |
| Uniform occurrences | every occurrence of a member of the block in an original constructor type, parameters of nested occurrences included, is applied to the block's universe parameters and to its parameter variables | syntactic | `uniform` (`inductive.rs:310-365`, called on every constructor type at `:938`; *read*) |
| Group order | a topological order of the ordinary groups by mention, and no own-prefix parameter | syntactic | `group_order` (`inductive.rs:2375-2470`, *read*) |

The last two rows are not in the signed plan. They are used only by the support half (section 5 and 0.3).

## 3. Well-formedness

### 3.1 The proof

`block_wf` is the signed plan with its conclusion re-cut. The chain, with the lemma each step is and where its Lean stands on the trunk:

| Step | Lemmas | Lean today |
|---|---|---|
| Worlds | `axEnv`, `axEnv_envWF`, `axEnvAux_get_base`, `axEnvAux_get_fam` (IT 2) | `T/Inductive/FamAx.lean:78-124` (*read* as declarations) |
| One metatheorem | `axInst_sound` and its commutation lemmas (IT 3), transcribed from `famAxTarget_to_noRec` | quarry `L/Check/FamAxBridge.lean` (3,294 lines, *measured*); no `axInst_sound` on the trunk (*measured* by grep over `T/`) |
| Four instances | congruence of axiom types, collapse into the predecessor, stage transport, restoration (IT 3) | as above |
| Readings descend | R1, R2 (IT 4) | to write |
| Collapse of a constructor context | C1, C2, C3 and the per-index judgments (IT 5) | to write; `PiApps.teleFin` in `L/Check/RigidTele.lean` (876 lines) |
| The block | `blockOf`; `primTerm`, `famIndTerm_eq_primTerm` (IT 7.1) | to write |
| `InductiveBlockWF` except auxiliary constructors | the table of IT 7.2; `RecAllowed` | to write |
| Auxiliary constructors | S1, S2, S3, `toPos`, the three fields of `AuxCtorWF` (IT 7.3) | to write |
| Submitted correspondence | the field exchange X and the clauses of IT 8 | statements in `T/Block.lean:176` (`SubmittedIndCorresp`) |
| Generated correspondence | G1 to G5 (IT 9) | `publicRule_iota_sound_primary`, `_aux` in `L/Check/InductiveBridge.lean` (9,472 lines) |
| Stage metatheory | slots, L0 to L8 (IT 10) | on the trunk: `T/Inductive/Slots*.lean`, `Coherence.lean`, `Stage*.lean` (about 4,400 lines in 11 files, *measured*); theorems `slots_back` (`SlotsBack.lean:389`), `inductiveWF_here` (`:604`) |
| The new rows denote | IT 11, items 0 to 6, and P1 | `T/Inductive/StepC.lean` (`StepBlockC`, `:89`) |

On the trunk the block's well-formedness is a field of the evidence a caller supplies (`wf : InductiveBlockWF E₀ I`, `T/Block.lean:419`, `T/Inductive/GeneratedAt.lean:217`; *read*). Under this plan it is a conclusion: the steps "one metatheorem" to "auxiliary constructors" are what is still to be proved.

### 3.2 What changes against the signed plan

1. **Readings are of trees, not of cells.** `Reads` replaces `ExprDenotes` under the views. The lemmas whose only job was to move a reading between arenas are not needed: the session theory's T4 (cells only grow) and `exprDenotes_rawTerm_eq` in S1 of IT 7.3. `reads_map` (a reading maps along an environment prefix) stays. Uniqueness of readings up to conversion (`exprDenotes_unique_defeq_gen`) and its stage form L8 stay as they are; they are statements about `ExprDenotes` and are restated for `Reads` with the same proof.
2. **The conclusion is `RowsDenote`, not the arm of a cut.** The catalogue equation, the ledger and the coupling at the new cut (T13, T14, T10 of IT 11) become the three clauses of `block_wf`: `RolesExtend` is T13 (a), (b); `NoNewAxiom` is T14; `RowsDenote` at the extended list is T10 items 1 to 6, with item 0 and item 3 true by the construction of `ρ'`.
3. **One statement in place of two.** The signed plan proves the arm for both values of `fullInd`. `block_wf` is the full form; the positional form's rule clause is a conjunct of it (IT, "Scope").
4. **Certified readings.** `StepBlockC` (IT 11) keeps a projection certificate in each stage reading because the module theory transports it. That requirement is unchanged and belongs to milestone 6; `RowsDenote` is stated with certified readings so that nothing has to be recovered later.
5. **The predecessor is any denoting one.** The signed plan's evidence is "for every coupled `W₀`". Here it is "for every `P : Pred` with the given rows". The proof uses the predecessor only through `EnvWF`, `RowsDenote` at the rows the block mentions, and the container rows' field exchanges; this is the same use.

### 3.3 Universe coverage, checked clause by clause

| Clause of `InductiveBlockWF` | Depends on the level being positive? |
|---|---|
| `params`, `indices` | no: `TeleWF` with the trivial level predicate |
| `CtorWF` (ordinary fields, recursive fields, target indices) | no: `FieldWF` has no level bound |
| `AuxSortWF.relevance`: `I.level ≤ imax I.level L` for the container's level `L` at the entry's universes | no: from `L = I.level` it is `l ≤ imax l l`, true at every valuation (IT 7.2) |
| `AuxSortWF.params`, `AuxCtorWF` | no: family-only typing and conversion |
| `RecAllowed` (large elimination) | uses the level, and is proved by cases on it (IT 7.2): a block with more than one expanded member eliminates into every sort only when `1 ≤ level`; the one-constructor case gives level zero or index-determined fields |

So a nested block in `Prop` or at `Sort u` is covered by `block_wf` with no extra hypothesis.

## 4. Support for a flat block

`reg = []`, so `ι.nnested = 0` and the goal is `I.SetSmall E₀` (`M/SetSemantics/Environment/Inductive/Constructor.lean:60-64`; *read*): `LevelOK` of every ordinary field's level, and `SetRegular` of every recursive field. `I.LevelOK l` is `imax l I.level ≤ I.level` (`M/Syntax/Inductive/Basic.lean:451-452`; *read*).

**F1 (`levelOK_of_bound`).** If `level = 0 ∨ u ≤ level` then `imax u level ≤ level`. *Proof.* Levels are compared at every valuation `ν`. If `level` is zero the left side is `imax u 0 = 0`. Otherwise `u ≤ level` and `imax u level ≤ max u level ≤ level` at `ν`. The disjunction is the kernel's test as the evidence records it (IT 6.4), read at each valuation: its first branch is `level` identically zero. ∎

**F2 (`levelOK_of_pi`).** If `(Δ).pi B` has sort `u` in a well-formed environment, `B` has sort `level` and `LevelOK u`, then every entry of `Δ` has a sort `v` with `LevelOK v`. *Proof.* By uniqueness of sorts (`M/Metatheory/Unique.lean`) `u = imax v₁ (imax v₂ (… level))`. At a valuation where `level` is zero, `imax vᵢ level = 0`. Where it is positive, every `imax` in `u` is a `max`, so `vᵢ ≤ u`, and `LevelOK u` gives `u ≤ level`. ∎

**F3 (`setSmall_of_ev`).** *Proof.* The first conjunct is F1 at each ordinary field, whose level in `blockOf` is `u f` (IT 7.1). For a recursive field `g`:
- `TeleWF E₀ I.LevelOK Γ (Δ g)°`: the telescope is typed in the predecessor by the second consequence of IT 5.2, and its levels are `LevelOK` by F2 applied in the expanded world to the exit conversion `Φ g ≡ (Δ g).pi (F (t g) P (κ g))` at `.sort (u g)`, with F1 for `u g`; C2 of IT 5.2 carries each entry's sort to the predecessor unchanged.
- `idx₀ i := (κ g i)°`. The equation `fd.indices i = (idx₀ i).map (.step .refl)` is the definition of `blockOf` (IT 7.1).
- `I.IdxWF E₀ (Γ ++ tele) …  idx₀`: each `(κ g i)°` is typed at its entry of the target's index telescope in the predecessor, again the second consequence of IT 5.2. ∎

That the binder domains are typed in the predecessor is strict positivity: the walk refuses a family occurrence in a domain (IT 5.2), and the collapse removes the families from what remains.

## 5. Support for a nested block

The goal is `I.NestedSupported₀ E₀` (`M/Typing/NestedSupported.lean:681-697`; *read*). Its four top-level fields and the graph, in order.

**N1 (primary fields).** `ordSmall`, `recSmall`, `recIdxNoHere`: F1, F2 and the definition of `blockOf`, as in F3, for the primary constructors. The field bound is recorded for every expanded member's fields (IT 6.4), so the same lemmas apply to auxiliary members in N4.

**N2 (`primAuxParamsUniform`).** If a primary recursive field targets the auxiliary sort `a`, every parameter of `a` is `SelfUniform`: each occurrence of the new head in it is a primary former at the block's universe parameters and parameter variables. *Proof sketch.* The parameter is `primMap (d a q)` (IT 7.1), and `d a q` is the reading of the occurrence's parameter tree at the block's parameter locals. A family occurrence in that tree is a primary former at the block's universe parameters applied to the block's parameter variables: `uniform` walks the whole of every original constructor type, the parameters of a nested occurrence included and whether or not a field shows them, and refuses any other occurrence (`inductive.rs:310-365`, `:938`; *read*, located by the second reviewer), and the tree mentions no local other than the parameters: the kernel refuses a nested occurrence whose parameters have a loose bound variable (`replace_uncached`, `inductive.rs:2676-2679`; *read*). `primMap` sends a family axiom applied to the parameters to the former's node at the parameter variables (`famIndTerm_eq_primTerm`, IT 7.1). ∎

**N3 (the state table).** Each registry entry `a` has the state `ofAux I a`: head `η a`, sort `s' a`, levels `us a`, parameters `primMap (d a q)` (IT 7.1). `S` enumerates the distinct states among these, and `auxIdx a` is the position of `ofAux I a` in it. `haux` and the injectivity of `S` hold by construction; `auxIdx` need not be injective (0.3, part 1). Everything asked of a state depends on the state alone, so it may be proved at any entry that has it. `paramsTyping` is `AuxSortWF.params` (IT 7.2). `levelRel` and `levelOk` follow from the level equality of the evidence by `levelRel_of_eval_eq` and `levelOk_of_eval_eq` (`L/Check/NestedSetSupported.lean:69-93`; *read* as declarations), which are pure Metalean and move into the theory library.

**N4 (`NestedCtorValid` for each state and constructor).** Fix an entry `a` and a constructor `c` of its container, with the expanded auxiliary constructor's written fields `Φ` and their exits. Let `toPos` be the container's field exchange carried to the entry (IT 7.3).
- `isChild f` for a positional ordinary field `f` of the container: the written field that `toPos` sends to `f` has a recursive exit.
- `ordNonChild`: the representative is `(O g)°`. Its conversion to the specialized container field is the exposure conversion of IT 6.4 moved by instance 3, S3 and `toPos`, in the sub-telescope form of C1 to C3 (IT 5.2, last paragraph) so that it is stated in the ordinary prefix. It avoids earlier child variables because a clean tree mentions no local of an earlier recursive field (IT 4, R2).
- `ordChild`: `tele := (Δ g)°`, `indices := (κ g)°`, the target the primary former or the registry state of the exit's target. `conv` is the route of `ihConv` in IT 7.3, in the ordinary prefix. `teleAvoids` is cleanliness of the domains of `Δ g`. `teleSmall` is F2 with N1's bound.
- `targetNoHere`, `recTeleNoHere`, `recIdxNoHere`: the container's positional expressions, substituted at the state's parameters, are syntactically images of predecessor expressions.
- `recTarget`: the state that a native recursive field of the container targets is a registry entry.

*Depth.* The first three items follow lemmas of the signed plan. The last two are stated and not yet argued. `targetNoHere` and its two companions ask a syntactic equality, while the evidence gives cleanliness of the specialized tree; the bridge is that a positional expression of the container mentions a parameter only if the tree it was read from does, or through a hidden projection parameter of a subject whose type mentions it, and such a subject is an earlier child field, on which the kernel refuses a dependence (IT 5.2). `recTarget` needs that the container's own auxiliary sort, instantiated at the state's parameters, is the registry entry the replacement found for the same occurrence in the container's public constructor type, as states and not only as trees.

**N5 (closure).** Every child target of N4 and every native recursive target is in `S`. *Proof sketch.* The replacement runs over the constructor list as it grows (`replace_ctors`, `inductive.rs:2330-2348`; *read*). At each application of an earlier inductive whose parameters mention a member of the block it reuses the entry with the same key or allocates one for every member of the container's mutual block (`replace_uncached`, `:2668-2703`; *read*), and an auxiliary's constructors are added and replaced in turn. So every nested occurrence in every expanded constructor has a registry entry (IT 8, `AuxDiscoverySpec`). ∎ *Depth:* stated, with the matching of N4's last item.

**N5′ (`child_is_mentioned`).** If a field of an expanded auxiliary constructor has a recursive exit whose target is the auxiliary of another group, that auxiliary's constant occurs in the constructor's replaced type. *Proof.* By induction on the walk: a step of head exposure rewrites the term by β, by ζ, or by unfolding a predecessor definition, and the constants of the result are among those of the term and of the definition's value; no predecessor definition mentions a private family. ∎ With it, the kernel's order gives the rank's inequality for every edge between two groups of ordinary containers.

**N6 (the zero graph).** Needed only for a zero-capable block.
- `idxTyping`: the per-index judgments of IT 5.1 for a child whose target is a state, moved as `ihIndices` in IT 7.3.
- `ihChild`: the induction-hypothesis slots of an auxiliary constructor of `I` are the recursive exits of the expanded auxiliary constructor (IT 7.1), and each recursive exit is a child of N4 or a native recursive field of the container; the agreement of telescopes and indices is that of `ihTele` and `ihIndices` with N4's `tele` and `indices`, which are images of the same `Δ g` and `κ g`.
- `injective`: by the construction of `S` in N3. Two entries with one state specialize the same container constructors at the same parameters and levels, so their slots' telescopes and indices agree up to family-only conversion, which is what `ihChild` compares.
- `rank`: open (0.3, part 3). Across groups of ordinary containers it is the kernel's order with N5′.

**`block_supported`.** N1 to N5 give `NestedSupported₀` at positive level by `nestedSupported₀_of_positive_states` (`L/Check/NestedSetSupported.lean:408-434`; *read*), where the zero branch is vacuous. At a zero-capable block N6 completes it, given the rank.

## 6. Size

| Part | Lines | Basis |
|---|---|---|
| `axInst_sound`, its commutation lemmas and four instances | 2,500–4,000 | the transcribed proof `famAxTarget_to_noRec` and its commutation lemmas are about 1,900 lines of `FamAxBridge.lean` (*signed*: LF:360-2283) |
| Collapse, the block, `InductiveBlockWF`, S1 to S3 | 1,500–3,000 | IT 4, 5, 7; `inductiveBlockWF_of_famAx` and its strengthening companions are about 450 lines for a weaker statement (`L/Check/InductiveSoundness.lean:488-942`, *signed*) |
| Submitted and generated correspondences on `Reads` | 1,500–3,000 | IT 8, 9; statements exist; G4's two lemmas are quarry in `InductiveBridge.lean` |
| Rows denote, P1 | 500–1,000 | IT 11 |
| Support, flat | 150–300 | section 4 |
| Support, nested, N1 to N5 | 1,000–2,500 | section 5; the layered bridge is 720 lines with the certificates as hypotheses |
| Zero graph without the rank | 300–800 | N6 |
| Rank | unknown | 0.3 |

The total of the known parts is 7,500 to 14,600 lines, against the plan's 6,000 to 12,000. The difference is the support half, which the plan's figure did not count separately.
