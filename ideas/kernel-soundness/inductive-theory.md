# Inductive declaration arm, theory side

**Draft by the Fable reviewer for joint review with the Astra reviewer. Unsigned; no proof work is authorized from it.** It is proved against `inductive-interface.md` and the session interface, and delivers `BlockArm index true h q` (session interface, section 2.2) for a safe block record `q` after a cut `h`. Metalean sources are `kernel/verification/metalean/Metalean` and refinement sources `kernel/verification/refinement`, both at `835d327e5a`; MT is `Metalean/Typing`, FR and MO as in the session theory plan.

## Scope

The theory library imports Metalean only. For a safe block record it takes the evidence of the run, stated in worlds built from the predecessor world alone, and proves the arm: it constructs the positional block and its decoration, proves `InductiveBlockWF`, builds the successor world, and proves `StepBlock`, the catalogue equation, the ledger and the coupling at the new cut. It proves nothing about Rust, cells' provenance or the checker's memory.

Only `fullInd = true` is planned. The positional variant types the unchanged installed rule at a redex in positional field order (`PositionalIndCorresp.recursorRulesTyped`, E/Realizes.lean:1364-1402; `posRuleRedexPiType`, E/Syntax.lean:458-484), which no constructor with a recursive field before an ordinary one satisfies; it waits for the amendment of that clause. The nested-discovery relation is taken with its level substitution as a parameter of the theory, and without private names in its occurrence guards, until the two statement decisions recorded in the inductive interface are made.

## 1. What `InductiveBlockWF` asks, and where the run establishes it

`InductiveBlockWF E I` (MT/Defs.lean:837-845) has four fields.

| Field | Judgment | World and context |
| --- | --- | --- |
| `params` | `TeleWF E _ .nil I.params` | predecessor, empty context |
| `indices s` | `TeleWF E _ I.params (I.indices s)` | predecessor, over the parameters |
| `ctors s c`, ordinary field `f` (`FieldWF`, :775-778) | `E[Γ] ⊢ fd.type : .sort fd.level` | predecessor, `Γ := I.params ++` the ordinary fields before `f` |
| `ctors s c`, recursive field (`RecFieldWF`, :781-790) | `TeleWF E _ Γ fd.tele`; each index in `DefeqNoRec E I` at the target's index type | telescope in the predecessor over `I.params ++ ctor.ordinaryTele`; indices family-only |
| `ctors s c`, `targetIndices` (`IdxWF`, :768-771) | each target index at its index type | predecessor, over `I.params ++ ctor.ordinaryTele` |
| `auxSorts a` (`AuxSortWF`, :824-834) | `relevance`; each parameter in `DefeqNoRec E I` at the container's parameter type; per constructor `ihTele`, `ihIndices`, `ihConv` (`AuxCtorWF`, :807-822) | family-only, over `I.params`, respectively over the specialized field telescope |

The run types every field in a world where the families are declared and every earlier field is a local. So the predecessor rows of the table are not what any check concluded. They are derived here, without any strengthening theorem about dropping constants or variables, by the collapse of section 3.

## 2. The three worlds of the evidence

All three are functions of the predecessor world `W₀` (coupled at `h`) and of typed readings in it, so no evidence item mentions `I`, the extension by `I`, or `InductiveBlockWF`.

1. **Predecessor.** `W₀` itself, read through `W₀.pub index h q.before` and `W₀.chk index h q.before`.
2. **Public family-axiom world** `FamAx W₀ As`. `As s : Expr W₀.ζ ℓ 0` is the reading of the `s`-th former's type, with `W₀.E[.nil] ⊢ As s : .sort _` from the former evidence. The environment is `W₀.E` extended by one `Entry.axiom (As s)` per primary family, in block order, each weakened along the entries before it; it is well formed by `EntryWF.axiom` (`Metalean/Typing/Env/Defs.lean:20-36`) and `EnvWF.snoc`. Its table is the predecessor's with each family row's placement bound to its axiom head.
3. **Expanded family-axiom world** `FamAx W₀ (As ++ Bs)`. The same with one further axiom per registry entry, `Bs a` being the reading of the auxiliary former's type, bound at a private placement that is not a row of the cut.

The engine's soundness needs a well-formed logical environment at every check; these two extensions are well formed before anything is known about the block.

## 3. One metatheorem and its three uses

**Instantiation of an axiom by a typed term.** Let `E₁ := E.snoc (.axiom A) ++ Δ` where `Δ` is a list of further entries, let `E′` be an environment with a map of the heads of `E` and of `Δ` into it, let `K` be a rule set of `E′`, and let `t` be a closed term of `E′` with `E′[.nil] ⊢[K] t{ls} : A′{ls}` at every level instance, `A′` the image of `A`. Then every judgment `E₁[Γ] ⊢ e₁ ≡ e₂ : T` maps to `E′[Γ′] ⊢[K] e₁′ ≡ e₂′ : T′`, where `′` replaces the axiom's head by `t` and maps the other heads. It is `Defeq.map` with a term in place of a head; the proof is the same induction on the derivation, the constant rule at the instantiated head being replaced by the typing of `t`, and every other rule commuting with the replacement. The exact statement over Metalean's `Sigs` morphisms, and a check that every rule of MT/Defs.lean is stable under the replacement, are the first items to write out; a rule that is not stable is a finding.

It is used three times.
- **Collapse into the predecessor.** From the expanded world: every family axiom `F : Π P idx, Sort L` is instantiated by `λ P idx, PUnit.{L}` through the seed's head (`Projection.lean:315, 324`, typing of `PUnit` and its unit at every level), and each earlier recursive field's local, whose type the positive walk shows convertible to `Π x, F P is`, is substituted by `λ x, PUnit.unit.{L}`. A constituent whose raw tree resolves no family slot and mentions no recursive local keeps its reading (section 4), and its typing arrives in the predecessor, in the context of the parameters and the earlier ordinary fields, at the sort the run inferred. This gives the predecessor rows of section 1.
- **Stage transport.** From the public or expanded world into `W₀.E.snoc (.inductive I)` at the family-only rule set: each family axiom is instantiated by the family's head term, which that rule set types. This gives the family-only rows of section 1 and the stage readings of `SubmittedIndCorresp`.
- **Restoration.** From the expanded world into the public one: each private family axiom is instantiated by `λ P idx, C.{us} ds[P] idx`, the container member at the registry entry's level vector and abstracted parameters, and each private constructor by the container's constructor at the same arguments.

For restoration the instantiating term is typed in three parts, kept separate. The auxiliary former's cells are the container member's stored type with levels instantiated and its parameter binders instantiated at `ds` (`kernel/src/inductive.rs:2573-2575` at `55f09f3508`); a syntactic lemma reads that specialization as the instantiation of the reading of the stored type. The container former's own reading and typing come from `CutSem.rows` at its row. The occurrence evidence types each `d_i` at the instantiated parameter domain, so the application rule types `C.{us} ds` at the remainder of the telescope. The equality of the container's result and index levels at `us` with the block's is a separate fact with a separate consumer, the universe conditions of the block; it never identifies the index telescope.

## 4. Readings under an instantiation

If a raw tree is read in a family-axiom world and resolves no family slot and no recursive local, then its reading maps under the instantiation to a reading of the same raw tree through the target table. Induction on the reading: a constant resolves to a predecessor head, on which the instantiation composed with weakening is the identity; a projection carries its hidden subject typing and decoration test, which are witnesses and map along the instantiation; literals and bound variables are unchanged. Coherence of readings then identifies the result with any other reading of the tree in the target. No statement is made about a denoted expression being syntactically independent of the families.

## 5. Per-index judgments

A terminal family application under the binders the walk peeled is typed in a family-axiom world, which is well formed. Its arguments are obtained at their telescope entries by `app_inv` and `const_inv` (MT/Inversion.lean:497, 82), Π-injectivity under `EnvWF` and a well-formed context (`TypeEq.forallE_inj`, `Metalean/Metatheory/Injectivity.lean:24-32`) and `PiApps.teleFin` (`layered/Layered/Check/RigidTele.lean:604-611`, a pure statement ported with `PiApps`), which gives each argument at its entry substituted at the earlier ones. Injectivity is used only in the two family-axiom worlds, never in the extension by `I`. The collapse then yields `IdxWF` in the predecessor for target indices; recursive indices and auxiliary data go through the stage transport and restoration.

## 6. The evidence

Syntactic data, independent of any world: the ordered universe parameters; the counts of the block; the discovery run and its registry; for each expanded constructor field the positive walk on cells with its exposures; the equality of each installed recursor type and rule right-hand side with the output of the generator on the views. Then, for every coupled `W₀`:
- in the predecessor, typed readings of the shared parameter domains and of each former's type, with the conversion of each former's type to its telescope ending in the common sort, and the conversions between parameter domains of different members;
- in the public family-axiom world, a typed reading of each original constructor's type and of each saved occurrence;
- in the expanded family-axiom world, a typed reading of each expanded constructor's type, the typing of each field domain at the run's context with its sort and the bound `L ≡ 0 ∨ b ≤ L`, and the typed conversions of the walk's exposures at each field.

The Lean structure for this, over the interface's views, is the next section to be written; it follows the interface's indexing by family, constructor and written field.

## 7. What exists and what the plan adds

The layered library already holds the consumer and most of the substitution machinery; their statements are pure Metalean and move into the theory library.
- `inductiveBlockWF_of_famAx` (`layered/Layered/Check/InductiveSoundness.lean:748-942`) proves `InductiveBlockWF E₀ I` for ordinary and nested blocks from: the predecessor facts `hp`, `hi`, `hauxIdx`, `hauxIdxEq`, `hlevelEq`, `hord`, `hrecTele`, `htgt`, `hauxRel`; the primary family-axiom facts `hauxParams`; and the extended family-axiom facts `hrecIdx`, `hauxIhTele`, `hauxIhIdx`, `hauxIhConv`, each given as a judgment in the family-axiom environment together with an equality or family-only conversion of its image to the positional component. This theorem is the target of the plan: sections 3 to 5 produce its hypotheses.
- `FamMap`, `FamTarget`, `substFamAxM`, `substFamAxCtxM` and their commutation lemmas with renaming, application, substitution and level instantiation (`layered/Layered/Check/FamAxBridge.lean:243-320, 360-720`) are the instantiation of family axioms by typed terms, for targets in `E₀.snoc (.inductive I)` at the family-only rule set, with `famMapPrimary` and `famMapExtended` as the two instances. The metatheorem of section 3 is their generalization to an arbitrary target environment and rule set, so that the collapse into the predecessor and the restoration into the public family-axiom world are instances of the same development.
- `stage1_strengthen_infer_sort_sound` and its companions (InductiveSoundness.lean:488-700) strengthen an engine certificate of a term that is clean as written to the predecessor world and a smaller local table. The plan does not use them: a constituent that is clean only after head exposure was never inferred by the engine, the collapse is needed for it, and the collapse then covers the written-clean case as well, without the premises those lemmas carry about known slots and local tables.

What the plan adds to these: the generalized instantiation; the collapse instance with `PUnit`; the reading lemma of section 4; the per-index derivation of section 5; the construction of `ι`, `I` and the decoration from the interface's syntactic data; both signed correspondences; and the successor world with its catalogue, ledger and coupling.

## 8. Still to be written

- The exact statement of the instantiation metatheorem and the rule-by-rule stability check.
- The construction of `ι`, `I` and the decoration from the evidence, including the field permutation and the auxiliary sorts from the registry.
- Each hypothesis of `inductiveBlockWF_of_famAx` from sections 3 to 5, with `hauxRel` and the case of a common level that can be zero.
- `SubmittedIndCorresp` (with `FamilyStageTable`, `AuxDiscoverySpec`, `TypedFieldExchange`) and `GeneratedRecCorresp`.
- The successor world with a decorated head (after `extendBindingSnocInd`, FR:758), `CatOK`, `LedgerT`, and `CutSem` at the new cut: the new rows' readings, constructor kinds, the `Reserved` clauses when the block is `Nat`, `Bool` or `Eq`, and `propProj` across an inductive step.
