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

## 4. Conservativity and the readings of clean trees

**R1 (conservativity).** With `T` the collapse (instance 2): if `X[Γ.map (famAxPrefix ζ₀ ℓ₀ k)] ⊢ e₁.map _ ≡ e₂.map _ : t.map _` then `E₀[Γ] ⊢ e₁ ≡ e₂ : t`. This is `axInst_sound` with `axInst T (e.map (famAxPrefix …)) = e` (`substFamAxM_of_prefix`, LF:655, restated). A family-axiom world proves nothing new about predecessor expressions.

**R2 (a clean tree's reading descends).** Notation of 5.2. Let a tree be clean at `params↑ ++ Φ[0:m]`: it resolves no family slot, in constants, projection owners and literal supports alike, and no local of an earlier recursive field occurs in it. If `x` is a reading of it (`ExprDenotes`, E/Syntax.lean:613-676 under the views) in `X` through the expanded table at that telescope, then `x° := (axInst T x).subst (σ m)` is a reading of the same tree in `E₀` at `.all` through the predecessor table at `Γ° m`, with the free map restricted to parameters and ordinary locals.

*Proof.* Induction on the derivation, generalized to a telescope extended by the binders inside the tree, with `σ m` lifted over them. `bound`, `sort`: unchanged cells. A free local is a parameter or an ordinary field, which `σ m` sends to its variable. `const`: the slot resolves to a predecessor placement, whose coordinate in `X` is the predecessor's mapped, and `denoteCoord` commutes with the prefix (the session theory's `reads_map`), so the image is the predecessor's denotation by R1's equation. `app`, `lam`, `pi`, `letE`: induction hypotheses. `natLit`, `strLit`: the denotations are closed and built at predecessor placements. `proj`: the owner is a predecessor structure with the same decoration; the subject's reading is the induction hypothesis; the hidden subject typing is a judgment of `X` and maps by C2 of 5.2 at the lifted substitution; the projection-motive witness speaks of predecessor heads only and descends by R1. ∎

R2 uses C1 and C2 of 5.2 at the same `m`, and C1 at `m` uses R2 only for fields before `m`, so the two inductions are one. The predecessor reading `x°` is typed whenever `x` is, by C2, and in the well-formed `E₀` at `.all` any other reading of the tree is convertible to it (`exprDenotes_unique_defeq_gen`, `layered/Layered/Check/SpinesAndCheckRules.lean:241`), so it is a `TypedRead`.

A reading with a projection carries hidden parameters chosen with the subject's type, so `x` need not be the image of a predecessor expression even for a clean tree, and `x°` may differ from the stage image of `x` in those parameters. For a clean tree without projections `x = x₀.map (famAxPrefix …)` syntactically, and then the stage image of `x` and the image of `x°` in the stage world are the same expression up to the renaming of field variables. With projections their conversion at the family-only rules is the restricted coherence of readings that the interface supplies; the theory uses it only in the typed field exchange.

## 5. Per-index judgments and the collapse of a constructor context

### 5.1 Per-index judgments

A terminal family application under the binders the walk peeled is typed in a family-axiom world, which is well formed. Its arguments are obtained at their telescope entries by `app_inv` and `const_inv` (MT/Inversion.lean:497, 82), Π-injectivity under `EnvWF` and a well-formed context (`TypeEq.forallE_inj`, `Metalean/Metatheory/Injectivity.lean:24-32`) and `PiApps.teleFin` (`layered/Layered/Check/RigidTele.lean:604-611`, a pure statement ported with `PiApps`), which gives each argument at its entry substituted at the earlier ones. Injectivity is used only in the two family-axiom worlds, never in the extension by `I`.

### 5.2 Collapse of a constructor context

Fix a constructor of an expanded member, `X := axEnv E₀ A` the expanded world in telescope form (`A j := (params ++ indices j).pi (.sort level)`, reached by instance 1), and `T` the collapse (instance 2). Let `Φ` be the telescope of its written fields as the run opened them, over `params↑ := params.map (famAxPrefix ζ₀ ℓ₀ k)`: `Φ g` is the reading of the type of the `g`-th field's local. For each field the walk and the evidence give one of:
- an ordinary exit with a clean tree, whose reading is `O g`, and `X[params↑ ++ Φ[0:g]] ⊢ Φ g ≡ O g : .sort (u g)`;
- a recursive exit with argument telescope `Δ g`, target `t g` and indices `κ g`, with `X[params↑ ++ Φ[0:g]] ⊢ Φ g ≡ (Δ g).pi (F (t g) P (κ g)) : .sort (u g)` and `TeleWF X _ (params↑ ++ Φ[0:g]) (Δ g)`.

Clean is as in section 4. For an expression `e` at `params↑ ++ Φ[0:m]` write `e° := (axInst T e).subst (σ m)`, with `σ m` defined next. The positional context is `Γ° m := params ++ (O g)°` over the ordinary `g < m`, in written order.

Define by recursion on `m` the substitution `σ m` from `Γ° m` into `axInstCtx T (params↑ ++ Φ[0:m])`: a parameter goes to itself, an ordinary field to its variable in `Γ° m`, and a recursive field `g` to `(Δ' g).lam PUnit.unit.{level}`, where `Δ' g := (axInstCtx T (Δ g)).subst (σ g)`.

**C1.** `E₀[Γ° m] ⊢ σ m ⊣ axInstCtx T (params↑ ++ Φ[0:m])`.

**C2.** If `X[params↑ ++ Φ[0:m]] ⊢ e₁ ≡ e₂ : t` then `E₀[Γ° m] ⊢ (axInst T e₁).subst (σ m) ≡ (axInst T e₂).subst (σ m) : (axInst T t).subst (σ m)`.

**C3.** If `e` is a reading of a clean tree at `params↑ ++ Φ[0:m]` then `e°` is a reading of that tree in `E₀` at `Γ° m` (R2 of section 4).

*Proof.* C2 at `m` is `axInst_sound` followed by `DefeqR.substitution` (MT/Substitution.lean:187) with C1 at `m`. C3 is R2, proved in the same induction. C1 is by induction on `m`; the step adds field `g = m`.
- Ordinary. The new variable has type `(O g)°` weakened. The required type is `(axInst T (Φ g)).subst (σ g)` weakened. C2 at `g` applied to the evidence conversion gives `E₀[Γ° g] ⊢ (axInst T (Φ g)).subst (σ g) ≡ (O g)° : .sort (u g)`, and `defeqDF` concludes.
- Recursive. C2 at `g` applied to the evidence conversion gives `(axInst T (Φ g)).subst (σ g) ≡ (Δ' g).pi (((params ++ indices (t g)).lam PUnit.{level}).wkClosed.apps _) : .sort (u g)`. The body β-reduces to `PUnit.{level}` by `ctx_lam_wkClosed_apps_beta_R` (LF:2364), whose substitution premise is the per-index judgments of 5.1 mapped by C2, and the reduction is carried under `Δ' g` by the Π congruence over a telescope (LF:2888, `typeEqNoRec_pi_congr`, restated for an arbitrary rule set). `TeleWF E₀ _ (Γ° g) (Δ' g)` is the evidence telescope mapped by C2 entry by entry, so `ctx_lam_typed_R` (LF:790) types `(Δ' g).lam PUnit.unit.{level}` at `(Δ' g).pi PUnit.{level}`, and `defeqDF` moves it to the required type. ∎

Consequences, each a positional component of section 7 obtained in the predecessor:
- for an ordinary field `f`: `E₀[Γ° f] ⊢ (O f)° : .sort (u f)`, from the run's `X[params↑ ++ Φ[0:f]] ⊢ Φ f : .sort (u f)`, the evidence conversion and C2, C3;
- for a recursive field: `TeleWF E₀ _ (Γ° g) (Δ g)°`, since each domain of `Δ g` is clean (the walk refuses a family occurrence in a domain and a dependence on an earlier recursive field, `kernel/src/inductive.rs:263-267`), and each index `(κ g i)°` at its entry of the target's index telescope, which is a predecessor telescope, from 5.1 and C2, C3 (the indices are clean by `ind_app`, :224-229, and :275);
- for the result: each target index at its entry of its family's index telescope over `Γ°` of all fields (clean by :224-229 and :1361-1366).
All of these are then weakened to the full ordinary telescope where the positional component asks it (`Defeq.wkN`, MT/Telescope.lean:246).

## 6. The evidence

The evidence is syntactic data over the interface's views, and typed items stated for every coupled `W₀` in the three worlds of section 2. Names of the syntactic data (`Member p r`, `BlockRaw H`, `OpenBinder H`, `FieldWalk`, `FieldExit`, `DiscoverAuxEntry`, `AuxSpecKey`, `GeneratedPackage`, `GenerateViews`) are the inductive interface's. `p` is the number of primary families, `r` the registry, `k := p + r.length`, `X₀ := axEnv E₀ As` the public and `X := axEnv E₀ (Fin.append As Bs)` the expanded world, both with written axiom types.

### 6.1 Formers (predecessor)

- The common universe parameters, and typed readings `As s : .sort (uA s)` of each written former type in `E₀[.nil]`.
- The common parameter telescope `params` with `TeleWF E₀ _ .nil params`, per former its index telescope `indices s` with `TeleWF E₀ _ params (indices s)`, the common level `level`, and `E₀[.nil] ⊢ As s ≡ (params ++ indices s).pi (.sort level) : .sort (uA s)`. These are the checks of the former phase with the WHNF steps that found the binders, as conversions.

### 6.2 Public constructors and occurrences (public family-axiom world)

- For each original constructor a typed reading `Cty s c` of its written type in `X₀[.nil]`.
- For each registry entry `a` and each parameter `q` of its container: a typed reading `d a q` of the abstracted parameter tree at `params↑`, with `X₀[params↑] ⊢ d a q : τ a q`, and the conversion in the same context of `τ a q` to the container's parameter type at the entry's levels and the earlier `d a _`. This is the full inference of the saved occurrence (`check_occurrences`, `kernel/src/inductive.rs:2345-2365`), split by 5.1.

### 6.3 Auxiliary formers (predecessor)

The formers of the expanded block, auxiliary ones included, are checked before any member is in scope (`check_formers_and_domains`, `kernel/src/inductive.rs:1003-1012`), so an accepted block has auxiliary former cells that read in the predecessor. For each registry entry `a` with container block `J` at head `η a`, sort `s' a`, levels `us a`:
- a typed reading `Bs a : .sort (uB a)` of the auxiliary former's cells in `E₀[.nil]`, the index telescope `auxIndices a` with `TeleWF E₀ _ params (auxIndices a)` (this is `hauxIdx`), and `E₀[.nil] ⊢ Bs a ≡ (params ++ auxIndices a).pi (.sort level) : .sort (uB a)`, as in 6.1;
- the equality of the container's result level at `us a` with `level` (`check_container_levels`, :2600-2627), which is `hlevelEq` since levels are a quotient.

`hauxIdxEq` is derived, not given. The auxiliary former's cells are the container former's stored type at `us a` with its parameter binders instantiated at the abstracted parameters (`add_auxiliary`, :2571-2573), so by the specialization lemma of 7.2 the stage image of `Bs a` is the instantiation at `us a` and `params q` of the reading of the container's stored former type. The container row's `CutSem.rows` conversion relates that reading to `(J.argTele (s' a)).pi (.sort J.level)` in `E₀`, Π-injectivity in the well-formed `E₀` splits it entry by entry, and the family-only substitution of the container's parameters by `params q` (typed by `hauxParams`) carries each entry's conversion into the stage world. Composed with the conversion of the first item and Π-injectivity again in `E₀`, this is the `TypeEqNoRec` between the entries of `auxIndices a` and the container's `indexType` at the auxiliary parameters.

### 6.4 Expanded constructors (expanded family-axiom world)

For each expanded member and constructor, with `Φ` its opened field telescope:
- a typed reading of the expanded constructor type in `X[.nil]`, and its conversion to `(params↑ ++ Φ).pi (F j P is)`;
- per field `g`: `X[params↑ ++ Φ[0:g]] ⊢ Φ g : .sort (u g)` and the bound `level = 0 ∨ u g ≤ level` (:1327-1328);
- per field `g` its `FieldWalk` with `FieldExit`, and the typed items of 5.2: the conversion of `Φ g` to the clean presentation or to `(Δ g).pi (F (t g) P (κ g))`, at `.sort (u g)`, and `TeleWF X _ (params↑ ++ Φ[0:g]) (Δ g)` on a recursive exit;
- the return application `F j P is` typed at `.sort level` in `X[params↑ ++ Φ]`;
- for a primary member, the comparison with the public constructor: the raw replacement relation of the signed discovery between the original and the expanded constructor trees, which is syntactic data.

### 6.5 Elimination and generation

The elimination choice with its per-field disjunction (fixed target index or propositional field) on the raw trees of the single constructor in the singleton case; and the equality of each installed recursor type and rule right-hand side with the output of `GenerateViews`, which is syntactic data.

## 7. Construction of the block and the hypotheses of the target theorem

The target is `inductiveBlockWF_of_famAx` (`layered/Layered/Check/InductiveSoundness.lean:748-942`), a pure Metalean theorem moved into the theory library together with `FamMap`, `FamTarget`, `famTargetPrimary`, `famTargetExtended` and their lemmas (LF). It proves `InductiveBlockWF E₀ I` for ordinary and nested blocks. Engine-level strengthening (`stage1_strengthen_infer_sort_sound` and companions, InductiveSoundness.lean:488-700) is not used: a constituent that is clean only after head exposure was never inferred by the engine, the collapse is needed for it, and the collapse then covers the written-clean case as well.

### 7.1 The block

`ι` is read off the syntactic data: universe count, parameter count, `p` sorts with their index counts, per constructor the numbers of ordinary and recursive exits with each recursive exit's argument count and target, and `r.length` nested sorts with the container's counts. The ordinary and recursive positions of a constructor are the stable partition of its written fields by exit; `decor.ctorPerm` is that partition and `decor.srcFields` the written telescope read in the stage world.

`I.params := params`, `I.indices := indices`, `I.level := level` (6.1). For a primary constructor: `ordinary f := ⟨(O f)°, u f⟩`, `recursive g := ⟨(Δ g)°, fun i => ((κ g i)°).map (.step .refl), _⟩`, `targetIndices i := (is i)°`, all from 5.2; the `NoSelfCtorRecr` side conditions hold because these expressions are images of predecessor expressions. For an auxiliary sort: `head := η a`, `sort := s' a`, `levels := us a`, and `params q := primMap (d a q)`, where `primMap` is the primary stage map of instance 3 written without reference to `I`:

```lean
def primTerm (params) (indices) (s : Fin p) (ls : Fin ℓ₀ → Level ℓ) : Expr (ζ₀.snoc (.inductive ι)) ℓ 0 :=
  (((params ++ indices s){ls}).map (.step .refl)).lam
    (.ind .here s ls (fun q => .var ⟨q.val, _⟩) (fun i => .var ⟨ι.nparams + i.val, _⟩))
theorem famIndTerm_eq_primTerm : famIndTerm E₀ I s ls = primTerm I.params I.indices s ls
```

The second is by unfolding `indHeadSpec` (`Metalean/Checker/Value/PartialHead.lean:707-714`), whose telescope is `I.argTele s`. This breaks the apparent circle: `substFamAx E₀ I` depends on `I` only through `I.params` and `I.indices`, which are fixed before the auxiliary parameters are defined. The auxiliary constructors' `ihTele` and `ihIndices` are the images under the extended stage map of the argument telescopes and indices of the recursive exits of the expanded auxiliary constructor, placed in the container's positional field order.

### 7.2 The hypotheses

| Hypothesis | From |
| --- | --- |
| `hp`, `hi` | 6.1 |
| `hord`, `hrecTele`, `htgt` | the three consequences of 5.2; `FieldWF` at `u f` |
| `hrecIdx` | 5.2 with both equality disjuncts: `idxFam := ((κ g i)°).map (famAxPrefix ζ₀ ℓ₀ k)`, `tyFam` the mapped index type; `substFamAxM_of_prefix` (LF:655) gives the two equalities and `DefeqR.map` along the prefix of `X` gives the judgment. The indices are family-free, so nothing of the family world is used |
| `hlevelEq`, `hauxRel` | 6.3; `hauxRel` is `l ≤ imax l l` after rewriting by `hlevelEq` |
| `hauxIdx`, `hauxIdxEq` | 6.3; `hauxIdxEq` by the derivation given there |
| `hauxParams` | 6.2 after instance 1, with the first equality disjunct by the definition of `params q` and the second disjunct from the conversion of 6.2 through `famAx_to_typeEqNoRec` (LF:2340) |
| `hauxIhTele`, `hauxIhIdx`, `hauxIhConv` | 6.4 for the auxiliary member after instance 1, with `Γ_fam` the expanded constructor's fields in the container's positional order. The `CtxEquivNoRec` with `allFieldTele .here … (.inr a) c` needs: the specialization lemma (the cells of an auxiliary constructor are the container constructor's stored type at `us a` and `d a _`, `add_auxiliary_ctor`, read as the instantiation of the container constructor's reading); the container row's `CutSem.rows` conversion of its stored type to its positional telescope under its decoration; and the replacement relation of 6.4. **Not yet written out.** |

Elimination: `I.RecAllowed` is proved by the case split of `recAllowed_of_generate_phase3` (`layered/Layered/Check/InductiveEndToEnd.lean:587-630`) restated over the evidence of 6.5. A block with more than one expanded member, in particular every nested block, has `Level.one ≤ I.level` whenever large elimination was chosen. In the singleton one-constructor case each ordinary field is propositional, giving level `.zero` (levels are a quotient, `Metalean/Level/Quot/Basic.lean:47`), or is literally a target index, giving `(targetIndices i).isVar` because `targetIndices` is the reading of the raw index tree and a raw field local reads as its variable; a recursive field cannot be a target index (`independent` on the returned indices, `kernel/src/inductive.rs:1358-1367`), so it is propositional, and since its type is `(Δ).pi (F P κ)` at level `imax … level`, uniqueness of sorts in the well-formed `X` (`Metalean/Metatheory/Unique.lean`) gives `level = .zero`.

## 8. Still to be written

- The statement of the restricted coherence of readings taken from the interface (section 4, last paragraph).
- The specialization lemma (statement and proof), used by 6.3 and by the three auxiliary hypotheses of 7.2, with the container row's conversion and the positional order of an auxiliary constructor's fields.
- `SubmittedIndCorresp` (with `FamilyStageTable`, `AuxDiscoverySpec`, `TypedFieldExchange`) and `GeneratedRecCorresp`, from 6.2, 6.4 and 6.5 through instance 3.
- The successor world with a decorated head (after `extendBindingSnocInd`, FR:758), `CatOK`, `LedgerT`, and `CutSem` at the new cut: the new rows' readings, constructor kinds, the `Reserved` clauses when the block is `Nat`, `Bool` or `Eq`, and `propProj` across an inductive step.
- The evidence of section 6 as one Lean structure over the interface's views.
