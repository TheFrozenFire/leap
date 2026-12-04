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

All three are functions of the predecessor world `W₀` (coupled at `h`) and of closed types typed in it, so no evidence item mentions `I`, the extension by `I`, or `InductiveBlockWF`. Write `ζ₀ := W₀.ζ`, `E₀ := W₀.E`, `ℓ₀` for the number of universe parameters of the block.

```lean
/-- `E₀` extended by `k` axioms of universe arity `ℓ₀` with the closed types `A j`, in order. -/
def axEnvAux (E₀ : Env ζ₀) (A : Fin k → Expr ζ₀ ℓ₀ 0) :
    (i : Nat) → i ≤ k → Env (famAxSigs ζ₀ ℓ₀ i)
  | 0, _ => E₀
  | i + 1, hi => (axEnvAux E₀ A i (Nat.le_of_succ_le hi)).snoc
      (.axiom ((A ⟨i, hi⟩).map (famAxPrefix ζ₀ ℓ₀ i)))
abbrev axEnv (E₀ : Env ζ₀) (A : Fin k → Expr ζ₀ ℓ₀ 0) : Env (famAxSigs ζ₀ ℓ₀ k) :=
  axEnvAux E₀ A k (Nat.le_refl k)
```

`famAxSigs`, `famAxPrefix`, `famAxHeadOf`, `classifyFamAxHead` and `unstepFamAxHead` are ported unchanged from `layered/Layered/Check/FamAxBridge.lean:37-90` (LF below). `famAxEnv E₀ params indices level` (LF:126) is `axEnv E₀ (famFormerType params indices level)` by unfolding; `axEnvAux_get_base`, `axEnvAux_get_fam` and `axEnv_envWF` are LF:176-222 and LF:149-175 with `famFormerType params indices level` replaced by `A` and the hypothesis `∀ j, ∃ u, E₀[.nil] ⊢ A j : .sort u` in place of `famFormerType_isType`.

1. **Predecessor.** `W₀` itself, read through `W₀.pub index h q.before` and `W₀.chk index h q.before`.
2. **Public family-axiom world** `axEnv E₀ As`, `k := p` the number of primary families. `As s : Expr ζ₀ ℓ₀ 0` is the reading of the `s`-th former's written type, with `E₀[.nil] ⊢ As s : .sort _` from the former evidence. Its table is the predecessor's with each family row's placement bound to `famAxHeadOf ζ₀ ℓ₀ p s`.
3. **Expanded family-axiom world** `axEnv E₀ (Fin.append As Bs)`, `k := p + r`, `r` the registry length. `Bs a` is the reading of the auxiliary former's cells, bound at a private placement that is not a row of the cut.

The engine's soundness needs a well-formed logical environment at every check; `axEnv_envWF` gives it for both before anything is known about the block. The axiom types here are the written ones. The theorem the plan targets (section 7) speaks of the worlds whose axiom types are in telescope form, `(params ++ indices j).pi (.sort level)`; the two have the same signature, hence the same expressions, and the first instance of section 3 identifies their judgments.

## 3. One metatheorem and its instances

**Instantiation of the axioms of `axEnv` by typed closed terms.**

```lean
structure AxInst (E₀ : Env ζ₀) (A : Fin k → Expr ζ₀ ℓ₀ 0) {ζ' : Sigs} (E' : Env ζ')
    (pre : E₀.as ⟶ E'.as) (K' : HeadRuleSet ζ') where
  term : (j : Fin k) → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ' ℓ 0
  term_instL : ∀ j {ℓ₁ ℓ₂} (ls : Fin ℓ₀ → Level ℓ₁) (ls' : Param ℓ₁ → Level ℓ₂),
    (term j ls){ls'} = term j (fun i => (ls i){ls'})
  term_typed : ∀ j {ℓ} (ls : Fin ℓ₀ → Level ℓ),
    E'[.nil] ⊢[K'] term j ls : ((A j).map pre.sigs){ls}
  base : HeadRuleSet.all.MapsTo pre.sigs K'

/-- `substFamAxM` (LF:276-315) with `.there η₀` replaced by `η₀.map pre.sigs` and `M.term` by `T.term`. -/
def axInst (T : AxInst E₀ A E' pre K') : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n → Expr ζ' ℓ n
def axInstCtx (T : AxInst E₀ A E' pre K') : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a b → Ctx ζ' ℓ a b

theorem axInst_sound (T : AxInst E₀ A E' pre K') {Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ 0 n} {e₁ e₂ t}
    (h : (axEnv E₀ A)[Γ] ⊢ e₁ ≡ e₂ : t) :
    E'[axInstCtx T Γ] ⊢[K'] axInst T e₁ ≡ axInst T e₂ : axInst T t
```

*Proof.* The proof of `famAxTarget_to_noRec` (LF:1240-2283) is an induction over all 25 constructors of `DefeqR` (MT/Defs.lean:93-339) and is transcribed with four replacements; nothing else in it depends on the target being `E₀.snoc (.inductive I)` at the family-only rules.
1. Every `.there η₀` becomes `η₀.map pre.sigs`, and every use of `(E₀.snoc (.inductive I)).get (.there η₀) = (E₀.get η₀).map (.step .refl)` (the local `hct1`, `hblk1`) becomes `Env.get_map pre η₀` (`Metalean/Syntax/Env.lean:158`).
2. Each of the 13 side conditions `K.allow η r` discharged there by `trivial` is discharged by `T.base _ _ trivial`. All of them are at images of predecessor heads: a head of kind inductive, quotient or definition is never a family axiom (`unstepFamAxHead`), and `constDF` at a family axiom is the next item.
3. `constDF` at `famAxHeadOf ζ₀ ℓ₀ k s`: the goal's type is rewritten by `axEnvAux_get_fam` and the commutation lemmas to `((A s).map pre.sigs){ls}.wkClosed`, and the goal is `DefeqR.wkClosed (T.term_typed s ls)` (MT/Context.lean:29).
4. The commutation lemmas `substFamAxM_rename`, `_apps`, `_subst`, `_inst`, `_instL`, `_of_prefix` (LF:360-660), `substFamAxCtxM_of_prefix`, `_append`, `_get` (LF:660-690) and `_paramType`, `_allMotiveType`, `_allCaseFnType`, `_allIndexType`, `_recField_instantiatedType`, `_quotRelType`, `_quotCompatType` (LF:954-1210) are restated for `axInst`. Their proofs use the defining equations, `term_instL`, closedness of `term` and replacement 1.

The structural rules (`var`, `symm`, `trans`, `sortDF`, `appDF`, `lamDF`, `forallEDF`, `defeqDF`, `beta`, `zeta`, `eta`, `proofIrrel`) commute by item 4. The head rules (`indDF`, `ctorDF`, `recrDF`, `etaStruct`, `iota`, `auxIota`, `delta`, the five quotient rules) are at predecessor heads and go as in `DefeqR.map` (MT/Map.lean:23), their `RecAllowed` and structure side conditions by `Inductive.recAllowed_map` and `h.map`. ∎

**Instance 1, congruence of the axiom types.** If `E₀[.nil] ⊢ A j ≡ A' j : .sort (u j)` for every `j` and each `A' j` is a type in `E₀`, then every judgment of `axEnv E₀ A` is the same judgment of `axEnv E₀ A'`. Take `E' := axEnv E₀ A'`, `pre` its prefix, `K' := .all`, `term j ls := .const (famAxHeadOf ζ₀ ℓ₀ k j) ls`; `term_typed` is `constDF` followed by `defeqDF` along the mapped, level-instantiated conversion (`DefeqR.map`, `Defeq.instLevel`, MT/InstLevel.lean:34). The lemma `axInst_id` (induction on the expression, by `classifyFamAxHead`) says this `axInst` is the identity. Used with `A' j := (params ++ indices j).pi (.sort level)`, the conversion being the former evidence (primary) and section 6.3 (auxiliary).

**Instance 2, collapse into the predecessor.** `E' := E₀`, `pre := .refl`, `K' := .all`, `A j := (params ++ indices j).pi (.sort level)` and `term j ls := ((params ++ indices j).lam (PUnit.{level})){ls}`, where `PUnit.{l}` is `.ind ηPU 0 (fun _ => l) Fin.elim0 Fin.elim0` at the seed's head `ηPU`, of type `.sort l` (`Projection.lean:315`). `term_typed` is `ctx_lam_typed_R` (LF:790-804) from `TeleWF E₀ _ .nil (params ++ indices j)` and `Defeq.instLevel`. Every family application in the image β-reduces to `PUnit.{level{ls}}` by `ctx_lam_wkClosed_apps_beta_R` (LF:2364). This instance is what removes the families from a judgment; section 5.2 removes the earlier recursive locals after it and states the result.

**Instance 3, stage transport.** `E' := E₀.snoc (.inductive I)`, `pre := .step .refl`, `K' := .noRec`, with `term` the family's own former: `famTargetPrimary` (LF:2321) for `k = p` and `famTargetExtended` (LF:3233) for `k = p + r`, where an auxiliary axiom goes to `famAuxTerm` (LF:2903), the η-expanded `sortType .here (.inr a)`, i.e. the container at the registry entry's levels and parameters. This instance is `famAxTarget_to_noRec` itself, with `famAx_to_typeEqNoRec` and `famAx_to_teleWFNoRec` (LF:2284-2360). It gives the family-only rows of section 1 and the stage readings of `SubmittedIndCorresp`.

No separate transport restores private families inside a family-axiom world. Metalean's auxiliary sort is the container application, so the image of an expanded constructor type under `famTargetExtended` already speaks of the container, and it is compared with the image of the original constructor type under `famTargetPrimary` in the stage world (section 6.4), using `famAuxTerm_apps_defeqNoRec` (LF:3075) for the β-steps.

## 4. Readings under an instantiation

If a raw tree is read in a family-axiom world and resolves no family slot and no recursive local, then its reading maps under the instantiation to a reading of the same raw tree through the target table. Induction on the reading: a constant resolves to a predecessor head, on which the instantiation composed with weakening is the identity; a projection carries its hidden subject typing and decoration test, which are witnesses and map along the instantiation; literals and bound variables are unchanged. Coherence of readings then identifies the result with any other reading of the tree in the target. No statement is made about a denoted expression being syntactically independent of the families.

## 5. Per-index judgments and the collapse of a constructor context

### 5.1 Per-index judgments

A terminal family application under the binders the walk peeled is typed in a family-axiom world, which is well formed. Its arguments are obtained at their telescope entries by `app_inv` and `const_inv` (MT/Inversion.lean:497, 82), Π-injectivity under `EnvWF` and a well-formed context (`TypeEq.forallE_inj`, `Metalean/Metatheory/Injectivity.lean:24-32`) and `PiApps.teleFin` (`layered/Layered/Check/RigidTele.lean:604-611`, a pure statement ported with `PiApps`), which gives each argument at its entry substituted at the earlier ones. Injectivity is used only in the two family-axiom worlds, never in the extension by `I`.

### 5.2 Collapse of a constructor context

Fix a constructor of an expanded member, `X := axEnv E₀ A` the expanded world in telescope form (`A j := (params ++ indices j).pi (.sort level)`, reached by instance 1), and `T` the collapse (instance 2). Let `Φ` be the telescope of its written fields as the run opened them, over `params↑ := params.map (famAxPrefix ζ₀ ℓ₀ k)`: `Φ g` is the reading of the type of the `g`-th field's local. For each field the walk and the evidence give one of:
- an ordinary exit with a clean tree, whose reading is `O g`, and `X[params↑ ++ Φ[0:g]] ⊢ Φ g ≡ O g : .sort (u g)`;
- a recursive exit with argument telescope `Δ g`, target `t g` and indices `κ g`, with `X[params↑ ++ Φ[0:g]] ⊢ Φ g ≡ (Δ g).pi (F (t g) P (κ g)) : .sort (u g)` and `TeleWF X _ (params↑ ++ Φ[0:g]) (Δ g)`.

Clean means: no family slot is resolved in the tree and no local of an earlier recursive field occurs in it. By section 4 a clean tree read in `X` at `params↑ ++ Φ[0:m]` has a predecessor reading over the parameters and the ordinary fields among the first `m`; write `e°` for it. The positional context is `Γ° m := params ++ (O g)°` over the ordinary `g < m`, in written order.

Define by recursion on `m` the substitution `σ m` from `Γ° m` into `axInstCtx T (params↑ ++ Φ[0:m])`: a parameter goes to itself, an ordinary field to its variable in `Γ° m`, and a recursive field `g` to `(Δ' g).lam PUnit.unit.{level}`, where `Δ' g := (axInstCtx T (Δ g)).subst (σ g)`.

**C1.** `E₀[Γ° m] ⊢ σ m ⊣ axInstCtx T (params↑ ++ Φ[0:m])`.

**C2.** If `X[params↑ ++ Φ[0:m]] ⊢ e₁ ≡ e₂ : t` then `E₀[Γ° m] ⊢ (axInst T e₁).subst (σ m) ≡ (axInst T e₂).subst (σ m) : (axInst T t).subst (σ m)`.

**C3.** If `e` is the reading of a clean tree at `params↑ ++ Φ[0:m]` then `(axInst T e).subst (σ m) = e°`.

*Proof.* C2 at `m` is `axInst_sound` followed by `DefeqR.substitution` (MT/Substitution.lean:187) with C1 at `m`. C3 is section 4 for the head part and, for the variables, the definition of `σ m` on parameters and ordinary fields; a recursive field's variable does not occur. C1 is by induction on `m`; the step adds field `g = m`.
- Ordinary. The new variable has type `(O g)°` weakened. The required type is `(axInst T (Φ g)).subst (σ g)` weakened. C2 at `g` applied to the evidence conversion, with C3 on its right side, gives `E₀[Γ° g] ⊢ (axInst T (Φ g)).subst (σ g) ≡ (O g)° : .sort (u g)`, and `defeqDF` concludes.
- Recursive. C2 at `g` applied to the evidence conversion gives `(axInst T (Φ g)).subst (σ g) ≡ (Δ' g).pi (((params ++ indices (t g)).lam PUnit.{level}).wkClosed.apps _) : .sort (u g)`. The body β-reduces to `PUnit.{level}` by `ctx_lam_wkClosed_apps_beta_R` (LF:2364), whose substitution premise is the per-index judgments of 5.1 mapped by C2, and the reduction is carried under `Δ' g` by the Π congruence over a telescope (LF:2888, `typeEqNoRec_pi_congr`, restated for an arbitrary rule set). `TeleWF E₀ _ (Γ° g) (Δ' g)` is the evidence telescope mapped by C2 entry by entry, so `ctx_lam_typed_R` (LF:790) types `(Δ' g).lam PUnit.unit.{level}` at `(Δ' g).pi PUnit.{level}`, and `defeqDF` moves it to the required type. ∎

Consequences, each a positional component of section 7 obtained in the predecessor:
- for an ordinary field `f`: `E₀[Γ° f] ⊢ (O f)° : .sort (u f)`, from the run's `X[params↑ ++ Φ[0:f]] ⊢ Φ f : .sort (u f)`, the evidence conversion and C2, C3;
- for a recursive field: `TeleWF E₀ _ (Γ° g) (Δ g)°`, since each domain of `Δ g` is clean (the walk refuses a family occurrence in a domain and a dependence on an earlier recursive field, `kernel/src/inductive.rs:263-267`), and each index `(κ g i)°` at its entry of the target's index telescope, which is a predecessor telescope, from 5.1 and C2, C3 (the indices are clean by `ind_app`, :224-229, and :275);
- for the result: each target index at its entry of its family's index telescope over `Γ°` of all fields (clean by :224-229 and :1361-1366).
All of these are then weakened to the full ordinary telescope where the positional component asks it (`Defeq.wkN`, MT/Telescope.lean:246).

## 6. The evidence

Syntactic data, independent of any world: the ordered universe parameters; the counts of the block; the discovery run and its registry; for each expanded constructor field the positive walk on cells with its exposures; the equality of each installed recursor type and rule right-hand side with the output of the generator on the views. Then, for every coupled `W₀`:
- in the predecessor, typed readings of the shared parameter domains and of each former's type, with the conversion of each former's type to its telescope ending in the common sort, and the conversions between parameter domains of different members;
- in the public family-axiom world, a typed reading of each original constructor's type and of each saved occurrence;
- in the expanded family-axiom world, a typed reading of each expanded constructor's type, the typing of each field domain at the run's context with its sort and the bound `L ≡ 0 ∨ b ≤ L`, and the typed conversions of the walk's exposures at each field.

The Lean structure for this, over the interface's views, is the next section to be written; it follows the interface's indexing by family, constructor and written field.

## 7. What exists and what the plan adds

The layered library already holds the consumer and most of the substitution machinery; their statements are pure Metalean and move into the theory library.
- `inductiveBlockWF_of_famAx` (`layered/Layered/Check/InductiveSoundness.lean:748-942`) proves `InductiveBlockWF E₀ I` for ordinary and nested blocks from: the predecessor facts `hp`, `hi`, `hauxIdx`, `hauxIdxEq`, `hlevelEq`, `hord`, `hrecTele`, `htgt`, `hauxRel`; the primary family-axiom facts `hauxParams`; and the extended family-axiom facts `hrecIdx`, `hauxIhTele`, `hauxIhIdx`, `hauxIhConv`, each given as a judgment in the family-axiom environment together with an equality or family-only conversion of its image to the positional component. This theorem is the target of the plan: sections 3 to 5 produce its hypotheses.
- `FamMap`, `FamTarget`, `substFamAxM`, `substFamAxCtxM` and their commutation lemmas with renaming, application, substitution and level instantiation (`layered/Layered/Check/FamAxBridge.lean:243-320, 360-720`) are the instantiation of family axioms by typed terms, for targets in `E₀.snoc (.inductive I)` at the family-only rule set, with `famMapPrimary` and `famMapExtended` as the two instances. The metatheorem of section 3 is their generalization to arbitrary axiom types, target environment and rule set, so that the congruence of axiom types and the collapse into the predecessor are instances of the same development.
- `stage1_strengthen_infer_sort_sound` and its companions (InductiveSoundness.lean:488-700) strengthen an engine certificate of a term that is clean as written to the predecessor world and a smaller local table. The plan does not use them: a constituent that is clean only after head exposure was never inferred by the engine, the collapse is needed for it, and the collapse then covers the written-clean case as well, without the premises those lemmas carry about known slots and local tables.

What the plan adds to these: the generalized instantiation; the collapse instance with `PUnit`; the reading lemma of section 4; the per-index derivation of section 5; the construction of `ι`, `I` and the decoration from the interface's syntactic data; both signed correspondences; and the successor world with its catalogue, ledger and coupling.

## 8. Still to be written

- The exact statement of the instantiation metatheorem and the rule-by-rule stability check.
- The construction of `ι`, `I` and the decoration from the evidence, including the field permutation and the auxiliary sorts from the registry.
- Each hypothesis of `inductiveBlockWF_of_famAx` from sections 3 to 5, with `hauxRel` and the case of a common level that can be zero.
- `SubmittedIndCorresp` (with `FamilyStageTable`, `AuxDiscoverySpec`, `TypedFieldExchange`) and `GeneratedRecCorresp`.
- The successor world with a decorated head (after `extendBindingSnocInd`, FR:758), `CatOK`, `LedgerT`, and `CutSem` at the new cut: the new rows' readings, constructor kinds, the `Reserved` clauses when the block is `Nat`, `Bool` or `Eq`, and `propProj` across an inductive step.
