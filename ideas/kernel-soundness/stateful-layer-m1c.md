# Stateful layer: milestone 1c, soundness of an inductive block

This file is the paper plan of milestone 1c of the [stateful layer plan](stateful-layer-plan.md): the inductive-block arm of the model's soundness. It is theory only. It speaks of a well-formed environment of the calculus, an abstract list of rows, and judgments; it does not mention the Rust state, handles or caches.

The text has not been compiled. Lean references are to the proof trunk `4a07cef17c`: `M/` is `kernel/verification/metalean/Metalean/`, `L/` is `kernel/verification/refinement/layered/Layered/`, `T/` is `kernel/verification/refinement/theory/SessionTheory/`. Rust references are to `kernel/src` at `f7b82d7bdb` unless a line says otherwise. "IT n" is section n of the signed [inductive theory plan](inductive-theory.md), whose Rust references are at `574a24aeff`. Each claim is marked *read* (file and line read for this plan), *measured* (a command), *signed* (taken from the signed plan without re-reading its sources) or *inferred*. The statements are over the calculus and abstract rows and do not depend on a kernel revision. The Rust lines are evidence for what the block's checks are; the three that the support half rests on (`group_order`, `has_own_prefix`, `replace_uncached`) are to be read again at whatever kernel the proof is finally stamped against.

**Status: co-signed by Fable and Astra** (through `b772d6d0cc`). Fable authored. Astra read the file in full against `M/Typing/NestedSupported.lean`, the zero-level model and checker files, `L/Check/NestedSetSupported.lean`, and `inductive.rs` (including `group_order` at `:2375-2470`), supplied parts 1 and 2 of 0.3 and the location of the uniform-occurrence test, and checked the revised 0.3, `block_supported`, the zero-check row, `N5′`, and `N7`. The signature covers the statements, the split into two theorems, sections 3 and 4, and the zero-check rank proof N7; as 0.4 says, N4's last two items and N5 remain stated only. The refusal in the kernel still waits on the log-only probe results and our review of the refusal diff. The generalisation of the zero check to nested containers (R1 to R4, N7, N8) was checked by Astra at `ee9b2b00f3`, with four points folded in here.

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

### 0.3 Support for a nested block whose level can be zero: closed by a kernel check

No hypothesis of this plan is left to a caller. Where the mathematics does not give a fact about every block the kernel accepts, the kernel checks it, and the plan proves that the check gives the fact.

**What the model needs.** For a nested block whose level is zero at some valuation (a block in `Prop`, or at `Sort u`, `Sort (imax u v)` and the like), `NestedSupported₀` asks for `NestedZeroGraph` (`M/Typing/NestedSupported.lean:626-677`, required by `:692-697`; *read*): the table of container states is injective; there is a rank on the states such that every ordinary-child edge out of a primary member of a state's family goes to a lower state, and every edge out of an auxiliary member of the family is either matched by an induction-hypothesis slot of that earlier container or goes to a lower state; and every induction-hypothesis slot of the new block matches a child or a native recursive field of its container state.

**Why a check and not a proof.** Nothing proves that a rank exists for every block the kernel accepts today.
- The Lean value kernel searches for one and declines the block when the search fails (`computeZeroRanks`, `verifyZeroRanks`, `M/Checker/Value/Check.lean:1526-1563`, `:1612-1618`; *read*).
- The layered bridge from the Rust derives support only at positive level (`nested_block_admit_and_setSupported`, `L/Check/NestedSetSupported.lean:446`, header `:21-27`; *read*).
- `group_order` (`inductive.rs:2375-2470`, called for every block at `:3078`; *read*) orders the groups whose container is not itself nested, across groups, and refuses a cycle and an own-prefix parameter (`:2352-2369`, `:2395`, `:2466`). It exempts groups of nested containers as sources and as targets (`:2407-2409`, `:2420`) and skips edges inside a group (`:2419`).
- We expect a rank to exist for every well-typed block. A proof would need a normalization argument for the type-level language, which the calculus does not have, and the set model cannot stand in for one at level zero, where every proposition denotes a subset of a one-element set (the second reviewer's analysis; *inferred*).

**The check.** It applies to a block with nested occurrences whose result level the kernel does not find positive at every valuation. It works on the block's *groups*: a group is the auxiliaries the kernel allocates for one nested occurrence, one for each member of the container's mutual block at the same levels and parameters.
- **R1. Templates.** For each group `G` with container block `K`: if `K` has no nested occurrence of its own, the template of `G` is `K`'s stored constructors. Otherwise the kernel runs its own discovery on `K`'s stored constructors, with `K`'s parameters as locals; the template is the auxiliaries this finds, each with its occurrence over `K`'s parameters, and the expanded constructor types of `K`'s members and of those auxiliaries. In this run the members of `K`'s own block are never taken as a container, as they were not when `K` was installed.
- **R2. Family.** Each template auxiliary's occurrence is instantiated at `G`'s levels and parameters, by the same level copy and parameter substitution the replacement uses, and looked up among the block's entries by the kernel's occurrence key. If one is missing, the block is refused; this includes the case where the level copy, applied once more on the template's path than on the block's, gives a level tree the key does not identify with the block's. The *family* of `G` is its own members and these entries.
- **R3. Matched mentions.** Take a family member of `G`, one of its constructors, and one field. If that field of the template constructor ends, after its products are peeled syntactically, in a member of `K`'s block or in a template auxiliary `τ`, and the same field of the block's auxiliary constructor ends, likewise, in the auxiliary of the entry that `τ` instantiates to (for a member of `K`'s block, the member of `G`), then that one mention, the head constant of the peeled field, is *matched*. No reduction is used. The domains of the peeled products and the arguments of the head are still searched for other auxiliaries.
- **R4. Order.** Every other occurrence of an auxiliary of an entry `e'` in a field of a family member of `G` is a constraint: the group of `e'` lies below `G`. A constraint from `G` to itself refuses the block. The kernel sorts the groups topologically by the constraints and refuses the block when there is a cycle.

For a block all of whose containers are ordinary, R1 and R2 do nothing, a matched mention is the container's own literal recursion, and R4 is `group_order` with one more refusal: an edge inside a group that is not the container's recursion.

None of R1 to R4 is in the kernel at `f7b82d7bdb`; `group_order` covers part of R4. They are a kernel item. A log-only probe of the all-ordinary case over the corpora found no real block affected: Mathlib and Init have no nested block that can live at level zero, and of the fifteen such blocks in the regression suite and one in the arena tests, two have a nested container and none has an unmatched edge inside a group (`/home/agent/scratch/arena/nested-probe-out/summary.txt`; *measured* by the kernel lead, recounted from the raw rows). The two with a nested container are valid Lean, which is why the check has R1 to R3 and does not refuse a nested container outright. Until R1 to R4 are in the kernel, `block_supported` is not provable of it for zero-capable nested blocks; with them it is, by N7 of section 5, and without any premise.

**What the check may refuse.** A zero-capable nested block with a cycle of unmatched mentions among its groups, one whose container hides its recursion behind a definition so that R3 does not see it, and one where R2 fails to find an instance. We expect the first never to happen for a well-typed block and the third never to happen at all; the probe of the extended check will say whether the second occurs.

**The two facts the proof of the rank uses**, both settled:
1. *The table of states is not the registry.* The kernel compares universe levels in an occurrence by their structure, so `max u v` and `max v u` give two registry entries (`same_level`, `nested_key.rs:5-21`; test `nested_keys_compare_levels_by_structure`, `inductive.rs:4339-4352`; *read*), while the calculus's levels are a quotient and the two entries are one state. The certificate does not ask the map from auxiliary sorts to states to be injective (`graph`, `M/Typing/NestedSupported.lean:692-697`; *read*), and the slot clause compares states through that map (`NestedIhChild`, `:573-576`; *read*). So the table is the list of distinct states (N3), and it is injective by construction. Found by the second reviewer.
2. *A child's target is mentioned.* A child of a state is a recursive exit of the expanded auxiliary constructor, and the exit's target is a private family that no declaration of the predecessor mentions. The walk reaches it from the written field by head exposure (β, ζ, δ at predecessor definitions; IT, "Scope"), and none of these steps creates a constant that is in neither the term nor a predecessor definition. So the target's auxiliary occurs in the replaced field (N5′). The argument is on the walk, which is syntax in `BlockLayout`, and not on the conversion judgment.

### 0.5 The rank without a kernel check: a candidate proof (Fable; not yet re-derived by Astra)

This subsection is a candidate for replacing 0.3's kernel check by a proof, with the kernel unchanged. It is one reviewer's argument and is not co-signed. If it holds, R1 to R4 are not needed and N7 is replaced by the theorem below; if it does not, 0.3 stands.

**What has to be shown.** `NestedZeroGraph.rank` asks for a number on states that decreases along every edge that is not backed by an induction-hypothesis slot of the container. By N4, N5′ and N8 every such edge from a state whose reading is `K p̄` goes to a state whose reading is a subterm of `θ[p̄]`, where `θ` is a subterm of an exposed field of `K`'s template (its constructors' fields and, for a nested `K`, its auxiliaries' expanded fields) that mentions no member of `K`'s block and none of its auxiliaries (a mention of one is matched, and a matched exit is backed; the second reviewer's `Mask` relation proves this for ordinary and nested containers alike), or to a state inside one of the `p_i`. Call these the *children* of `K p̄`, for any closed application of an inductive type former in the world `W`: the predecessor environment with the block's types as opaque constants. The child relation is syntactic and is preserved by substitution of levels and of the block's parameters. It is enough to show that it is well founded on the states of the block; the rank is then the height.

**Why no syntactic order does it.** A container can apply one of its parameters (`F (F α)`), and the parameter can be a partially applied inductive type declared after the container. The child is then larger in size, in head position and as a multiset of constants (the second reviewer's example `K₀ (D (D id)) P`). The unfolding is the head reduction of a typed higher-order program without recursion, and its termination is a normalization argument.

**The measure.** Let `m` be a set model of the predecessor environment, with a valuation of the levels and of the block's parameters, and the block's types interpreted by any elements of their kinds. For a closed term `t` of `W` write `⟦t⟧` for its value and `rk t` for the von Neumann rank of `⟦t⟧`. If `t` is a partial application of an inductive type former, its kind is a telescope ending in a sort, which is not a proposition, so `⟦t⟧` is a function in the set-theoretic sense: a set of pairs. Hence for every closed `a` such that `t a` is typed, `rk a < rk t` and `rk (t a) < rk t`, by soundness of the model (`⟦a⟧` is in the domain and `(⟦a⟧, ⟦t a⟧)` is a member of `⟦t⟧`).

**The relation.** `WF s` is accessibility of a state `s` under the child relation. `SubWF t` says every state that is a closed subterm of `t` is `WF`. Define `Good t` for closed typed terms by recursion on `rk t`:
- if `t` is an inductive type former applied to fewer arguments than it has parameters: `SubWF t`, and for every closed `a` with `t a` typed and `Good a`, `Good (t a)`;
- otherwise: `SubWF t`.
The recursion is well founded by the two inequalities above. A type former applied to exactly its parameters is a state, so `Good` of it, and of it applied further to indices, includes that state's `WF`.

**Fundamental lemma.** Every closed typed term of `W` is `Good`. *Proof.* By induction on the position of the latest inductive block the term mentions, then on the term. Variables do not occur (closed); a bound variable's occurrence makes the subterm not closed, and only closed subterms carry a claim. Constants: a constant that is not an inductive type former has `Good` equal to `SubWF`, which is vacuous for a constant. For an inductive type former `K` with block position `n`, assume every closed term mentioning only blocks before `n` is `Good`. Unfolding the definition along `K`'s parameters, `Good K` is: for all `Good` closed `p̄`, `WF (K p̄)` and `SubWF` of each `p_i`. The second is in `Good p_i`. For the first, a child of `K p̄` is a state inside some `p_i`, which is `WF` by `Good p_i`, or a state that is a subterm of `θ[p̄]` for `θ` as above; by the substitution lemma below `θ[p̄]` is `Good`, so the state is `WF`. Application `f a`, closed: `f` and `a` are `Good` by induction. If `f` is an inductive type former applied to fewer arguments than its parameters, `Good (f a)` is the definition of `Good f` at `a`. Otherwise `f a` is not a state and the states inside it are those inside `f` and `a`, so `SubWF (f a)` is `SubWF f` and `SubWF a`. Every other node: its closed subterms are closed subterms of its children. ∎

**Substitution lemma.** Let `θ` be a term over `K`'s parameters whose constants are before `K`'s block, and `p̄` closed and `Good`. Then every closed subterm of `θ[p̄]` that is the image of a subterm of `θ` without loose bound variables is `Good`. *Proof.* By induction on `θ`: a parameter gives `p_i`; a constant is `Good` by the outer induction; an application `f a` gives `f[p̄] a[p̄]` with both `Good`, and the application case of the fundamental lemma applies, which is where a parameter applied to arguments (`F (F α)` at `F := D c̄`) is handled: `Good (D c̄)` is exactly the statement that it may be applied to `Good` arguments. ∎

**Conclusion.** The fields of the block's own constructors are closed terms of `W`, so they are `SubWF`: every state of the block that occurs in them is `WF`, and every other state of the block is a descendant of one of those. So the child relation is well founded on the block's states, and the height is a rank. Self-application, the own-prefix shapes and every cyclic shape are excluded by the same fact, that a set does not contain itself, which is what the Cantor arguments used case by case.

**What this needs, and where it could fail.**
1. *A model of the predecessor and a valuation.* The measure exists only where the predecessor has a set model and the block's parameters have values. An environment with `sorryAx` has no model, and a block under an uninhabited parameter has no valuation. So the rank cannot be a model-free field of `NestedSupported₀`. It has to be proved inside the model construction, where the predecessor's model and the valuation are in hand and where the rank is used (one site, `BOf_subset_YCand`, `NestedZero.lean:2835`, by the second reviewer's reading). That is a change to metalean's support interface: `NestedZeroGraph` loses `rank`, and `addNestedInductive` proves it. It fits clause 4′ of the end statement, where model support is needed only for the parts of the environment whose axioms are standard.
2. *The model interprets a function type into a non-proposition as a set of functions*, with application as function application. To be confirmed in `M/SetSemantics`.
3. *The edges of the model's graph are among the children.* This is N4, N5′, N8 and the `Mask` lemma, stated here for `θ` free of the container's own block; the case of an exposure step that discards a mention is the same lemma.
4. *Size.* The relation and the two lemmas are about closed terms and one model, not about the kernel: an estimate of 600 to 1,500 lines, with the interface change of item 1.

### 0.4 Not yet at transcription depth

Support for a nested block at positive level has no open mathematics that I know of, but its derivation from the block's checks is new: the layered bridge takes the per-state certificates as hypotheses (`nestedStateValid₀_of_famAx`, `L/Check/NestedSetSupported.lean:259-300`; *read*) and nothing derives them from the evidence. Section 5 gives the chain of lemmas with a proof sketch for each. Two of them (N4 and N5) are stated but not yet argued step by step. They are proofs this plan still owes before it is complete; neither is taken as a premise.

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

theorem block_supported (P : Pred) {b reg rs} (hlay : BlockLayout P.rows b reg rs) (ev : BlockEv P b reg) :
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
| Group order | a position on the groups of ordinary containers such that a group comes after every other such group its auxiliaries' constructors mention, and no own-prefix parameter | syntactic | `group_order` (`inductive.rs:2375-2470`, *read*) |
| Zero check | for a block with nested occurrences whose level is not found positive: the templates, families, matched mentions and group order of 0.3 (R1 to R4) | syntactic | not in the kernel at `f7b82d7bdb`; the kernel item of 0.3 |

The last three rows are not in the signed plan. They are part of `BlockLayout` and are used only by the support half (section 5 and 0.3).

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

**N5′ (`child_is_mentioned`).** If a field of an expanded auxiliary constructor has a recursive exit whose target is an auxiliary, that auxiliary's constant occurs in the constructor's replaced type. *Proof.* By induction on the walk: a step of head exposure rewrites the term by β, by ζ, or by unfolding a predecessor definition, and the constants of the result are among those of the term and of the definition's value; no predecessor definition mentions a private family. ∎ With it, the kernel's order gives the rank's inequality for every edge between two groups of ordinary containers, and R4 sees every edge inside a group.

**N6 (the zero graph).** Needed only for a zero-capable block.
- `idxTyping`: the per-index judgments of IT 5.1 for a child whose target is a state, moved as `ihIndices` in IT 7.3.
- `ihChild`: the induction-hypothesis slots of an auxiliary constructor of `I` are the recursive exits of the expanded auxiliary constructor (IT 7.1), and each recursive exit is a child of N4 or a native recursive field of the container; the agreement of telescopes and indices is that of `ihTele` and `ihIndices` with N4's `tele` and `indices`, which are images of the same `Δ g` and `κ g`.
- `injective`: by the construction of `S` in N3. Two entries with one state specialize the same container constructors at the same parameters and levels, so their slots' telescopes and indices agree up to family-only conversion, which is what `ihChild` compares.
- `rank`: N7.

**N7 (`rank_of_zero_check`).** Let the block have nested occurrences and a level the kernel did not find positive, so that `BlockLayout` holds the templates, families and matched mentions of R1 to R3 and a position `pos` on the groups that respects every constraint of R4. Define `rank k` as the least `pos g` over the groups `g` that contain an entry whose state is `S k`. Then `rank` satisfies `NestedZeroGraph.rank`. *Proof.* Fix a state `k₀`, and let `g*` be a group of least position among those containing an entry of state `S k₀`, so `rank k₀ = pos g*`. Let `K` be its container block. A group holds an auxiliary for every member of `K` at the same levels and parameters (`replace_uncached`, `inductive.rs:2690-2702`; *read*).
- *Primary members.* Let `S k` be the member `s₁` of the family of `S k₀`; `g*` has an entry `e` of that state. Let an ordinary positional field `fd` of a constructor of that member be a child with target a state `k'`. By N4 the written field of `e`'s expanded constructor that corresponds to `fd` has a recursive exit, whose target is the auxiliary of an entry `e'` of state `S k'`; by N5′ that auxiliary occurs in the replaced field. The mention is not matched: if it were, R3 says the same field of `K`'s template constructor literally ends in a member of `K`'s block or in one of `K`'s own auxiliaries, so `K`'s own walk exits recursively on it and it is a recursive positional field of `K` (IT 7.1, the partition of the written fields by exit), against `fd` being ordinary. So R4 has the constraint, `pos (group e') < pos g*`, and `rank k' ≤ pos (group e') < rank k₀`.
- *Auxiliary members.* Let `S k` be the member of the family of `S k₀` at `K`'s auxiliary sort `a₁`. `K`'s auxiliary sorts are the auxiliaries of its template, since the template is the run that installed `K` (N8), and the instance `e` that R2 found for `a₁`'s template auxiliary has state `S k` (N8). Take an edge out of `e` at a constructor and field, an ordinary child or a native recursive field of the auxiliary's container, to a state `k'`. By N4 (the field exchange and `recTarget`) the edge is a recursive exit of the corresponding written field of `e`'s expanded constructor, whose target is the auxiliary of an entry `e'` of state `S k'`, and that auxiliary occurs in the field (N5′). If the mention is matched, the template field ends literally in a member or auxiliary `τ` of `K`, so it is a recursive exit of `K`'s expanded auxiliary constructor and therefore one of `K`'s induction-hypothesis slots at that position, with target `τ` (IT 7.1); `e'` is the instance of `τ`, and the slot's telescope and indices and the edge's are the specializations at the state's levels and parameters of the same telescope and indices of `K` (S1 of IT 7.3). That is `NestedOrdEdgeBacked`, respectively `NestedRecEdgeBacked`. If it is not matched, R4 gives `rank k' ≤ pos (group e') < rank k₀`. ∎

**N8 (templates are the container's own block).** (a) Running the discovery on `K`'s stored constructors in a later environment gives the registry and, after the parameter binders, the field domains of the expanded constructors that the run which installed `K` gave: the discovery reads only `K`'s rows and the rows of the containers it meets, all installed before `K`, and no later declaration changes them. Two differences between the runs are removed or shown harmless (found by the second reviewer, `inductive.rs:563-585, 2204-2216, 2668-2676`): `K` is itself declared at the later run, which is why R1 excludes its members as containers; and the parameter locals are built through the binder-annotation gadgets, which may be declared after `K`, but they affect only the parameter domains, which R3 peels and discards. (b) The occurrence of a template auxiliary, instantiated at a group's levels and parameters, reads as the state `(S k₀).fam (.inr a₁)`: the level copy and the substitution commute with reading (S1 of IT 7.3). *Depth:* stated. The second reviewer read every helper of `Nested::new` and `replace_ctors` for (a) and found no dependence beyond the two above; that reading is to be repeated at the kernel item's SHA.

The minimum over entries is what makes the argument indifferent to a state having several registry entries. If the kernel found the level positive, the zero branch of `NestedSupported₀` is empty: `positive` gives `1 ≤ I.level` (`one_le_of_terms_positive`, cited in `L/Check/NestedSetSupported.lean:404-406`; *read* as text).

**`block_supported`.** N1 to N5 give `NestedSupported₀` at positive level by `nestedSupported₀_of_positive_states` (`L/Check/NestedSetSupported.lean:408-434`; *read*), where the zero branch is vacuous. At a block whose level the kernel did not find positive, N6 and N7 complete it.

## 6. Size

| Part | Lines | Basis |
|---|---|---|
| `axInst_sound`, its commutation lemmas and four instances | 2,500–4,000 | the transcribed proof `famAxTarget_to_noRec` and its commutation lemmas are about 1,900 lines of `FamAxBridge.lean` (*signed*: LF:360-2283) |
| Collapse, the block, `InductiveBlockWF`, S1 to S3 | 1,500–3,000 | IT 4, 5, 7; `inductiveBlockWF_of_famAx` and its strengthening companions are about 450 lines for a weaker statement (`L/Check/InductiveSoundness.lean:488-942`, *signed*) |
| Submitted and generated correspondences on `Reads` | 1,500–3,000 | IT 8, 9; statements exist; G4's two lemmas are quarry in `InductiveBridge.lean` |
| Rows denote, P1 | 500–1,000 | IT 11 |
| Support, flat | 150–300 | section 4 |
| Support, nested, N1 to N5 | 1,000–2,500 | section 5; the layered bridge is 720 lines with the certificates as hypotheses |
| Zero graph | 300–800 | N6 |
| Rank from the zero check | 400–900 | N7, N8 |

The total is 7,900 to 15,500 lines, against the plan's 6,000 to 12,000. The difference is the support half, which the plan's figure did not count separately.
