# Milestone 1c (Nested Inductives) — Remaining Obligations & Risk Pass

Read-only audit of `origin/model-m1c` (`7639bd3753`) and `origin/model-m1c-exports` (`548185e2f5`) against the signed 1c specs (`stateful-layer-m1c.md` and `stateful-layer-m1c/{ctor-valid,zero-graph,provenance,layout,primary-states,partial-replacement}.md`) and `model-wave2`'s façade contract in `theory/Model/Inductive.lean`.

There are **0 literal `sorry`s** and **0 `axiom`s** in `theory/` across both 1c branches. All remaining 1c obligations are unwritten definitions/theorems or façade replacements (**22 items total**: **15 S, 6 M, 1 L**). No statement looks false; four concrete API/proof-sketch catches and one major proof shortcut (`recBacked_of_matched`) are detailed below.

## Summary by group

| Group | File | Remaining items | Sizes | Primary blocker |
| --- | --- | ---: | --- | --- |
| A. `CtorValidProof` tail (`ctor-valid.md` §§3.2–4) | `theory/Model/Inductive/CtorValidProof.lean` | 7 | 6 S, 1 M | None (all §1–3.1 helpers proved) |
| B. `ZeroGraph` & `block_supported` (`zero-graph.md` §§3–7) | `theory/Model/Inductive/ZeroGraph.lean` | 10 | 5 S, 4 M, 1 L | Group A (`nestedCtorValid`, `cert_*`, `aux_ordChild` data, `aux_recField_eq_exit`) |
| C. Façade & branch merge (`stateful-layer-m1c.md` §1.2) | `theory/Model/Inductive.lean`, `Model/Step.lean` | 5 | 4 S, 1 S | Group B (`block_supported`) |
| **Total** | | **22** | **15 S, 6 M, 1 L** | |

## Already proved (0 sorry)

- **Metalean prerequisites (`origin/model-m1c`):** `NestedSupported₀`, `NestedZeroGraph`, `NestedRankAt`, `NestedOrdEdgeBacked`, `NestedRecEdgeBacked`, `NestedIhChild`, `SelfUniformNoRec`, `NestedModel`, `NestedZero`.
- **Well-formedness, `RowsDenote`, flat/primary/uniform support (`origin/model-m1c`):** `BlockWF.{blockOf_wf, blockOf_envWF, blockOf_recAllowed}`, `RecFinal.blockOf_recursor_rowReadsT`, `Corresp.{canonBlockEv, block_wf, blockOf_rowsDenote}`, `FlatSupport.flat_setSupported`, `PrimaryStates.{nested_ordSmall, nested_recSmall, nested_recIdxNoHere, nestedStates, nestedStates_paramsTyping, nestedStates_levelRel, nestedStates_levelOk, nestedStates_haux}`, `Uniform.blockOf_primAuxParamsUniform`.
- **`PartialRepl` & `CtorValid` (`origin/model-m1c`):** `PartialRepl.{of_replaceBodyAt, step_expose_fwd, step_expose_bwd, unannotates_fwd, unannotates_bwd, eq_of_no_priv, scoped, reads_exists}`, `SpecOrigin.*`, `aux_recField_isRec`, `ordBefore_ordCut`, `ordToDefAuxRen`, `ordBefore_wrRec`, `ordToDefAuxRen_avoids`, `registry_keys_nodup`, `ordCtx_ren_wf`, `aux_ordNonChild`, `aux_ordChild`, `aux_targetNoHere`, `aux_recTarget_matches`.
- **Exports, `RecRules`, `Provenance`, `ReplaceAgree`, `ZeroGraph` prefix (`origin/model-m1c-exports`):** all 11 `BlockRows.*` lemmas (including `nonRec_primary` and `rename`) and `zeroCheckNestedOK_iff_trig` in `Exports.lean`; `blockRoles_safe_shape` and all 3 `Provenance.*` wrappers (`former_extra`, `recursor_rules_oriented`, `recursor_head_typed`) in `RecRules.lean`; `Installed`, `Pred.Provenance`, `provenance_seed`, `provenance_ext` in `Provenance.lean`; `replaceQueueAt_agree`, `catalogue_find_agree`, `replaceQueueAt_noalloc` in `ReplaceAgree.lean`; `group_of_entry`, `sibEntry`, `sibEntry_self`, `sibEntry_state`, `groupRank`, `matchedHead`, `exit_mentions_priv`, `zero_capable_iff`, `installed_{type_coords,sibs,template,run,dims}`, `FamilyMap`, `familyMap_of_layout`, `famAux_state`, `zero_idxTyping` in `ZeroGraph.lean`.

## Complete obligation inventory

Confidence rank runs from **1** (highest risk / least spelled-out proof) down to **Routine** (direct assembly or 10–30 line corollary).

| # | Item | File | Blocker | Size | Risk rank |
| ---: | --- | --- | --- | :---: | :---: |
| 1 | Strengthen `aux_ordChild` return type with `pf.arity`/`pf.tele`/`pf.indices` equations | `CtorValidProof.lean:7314, 8537` | None | S | Routine (unblocks #12, #15) |
| 2 | `aux_recField_valid` (`recTeleNoHere` + `recIdxNoHere`, step 4 of `ctor-valid.md` §3.2; factor `aux_recField_walk` + `aux_recField_eq_exit`) | `CtorValidProof.lean` | None | M | **Rank 3** |
| 3 | `auxRecTargetIdx` & `auxRecTargetMatch` | `CtorValidProof.lean` | None (wraps `aux_recTarget_matches`) | S | Routine |
| 4 | `nestedCtorValid` (structure assembly) | `CtorValidProof.lean` | #1, #2, #3 | S | Routine |
| 5 | `cert_child_exit` (+ `cert_child_data`) | `CtorValidProof.lean` | #1, #4 | S | Routine |
| 6 | `cert_rec_exit` | `CtorValidProof.lean` | #3, #4 | S | Routine |
| 7 | `cert_rec_key_sibling` & `cert_rec_key_aux_spec` | `CtorValidProof.lean` | #3, #4, `aux_recField_isRec` | S | Routine |
| 8 | `sibEntry_recTarget` | `ZeroGraph.lean` | #7 (`cert_rec_key_sibling`) | S | Routine |
| 9 | `no_child_in_group` | `ZeroGraph.lean` | #5 (`cert_child_exit`) | M | **Rank 4** |
| 10 | `zero_rank_ordinary` | `ZeroGraph.lean` | #5, #8, #9 | S | Routine |
| 11 | `cert_rec_key_aux` | `ZeroGraph.lean` | #7 (`cert_rec_key_aux_spec`) | S | Routine |
| 12 | `backed_of_matched` (`NestedOrdEdgeBacked`) | `ZeroGraph.lean` | #1, #5, `familyMap_of_layout`, `famAux_state` | L | **Rank 1** |
| 13 | `recBacked_of_matched` (`NestedRecEdgeBacked`) | `ZeroGraph.lean` | #11, `familyMap_of_layout`, `famAux_state` | M | **Rank 2** |
| 14 | `zero_rank_nested` (+ helpers `primary_matchedHead_none`, `matchedHead_eq_some_or_none_of_exit`) | `ZeroGraph.lean` | #5, #8, #11, #12, #13 | M | **Rank 5** |
| 15 | `zero_ihChild` (`NestedIhChild`, ordinary + recursive branches) | `ZeroGraph.lean` | #1, #2 (`aux_recField_eq_exit`), #5, #6 | M | **Rank 3** |
| 16 | `nestedStateValid₀` & `block_zeroGraph` | `ZeroGraph.lean` | #4, #10, #14, #15 (`zero_idxTyping` done) | S | Routine |
| 17 | `block_nestedSupported₀` & `block_supported` | `ZeroGraph.lean` | #16 (`PrimaryStates`, `Uniform`, `FlatSupport` done) | S | Routine |
| 18 | Replace façade stubs (`BlockRows`, `BlockCheckEv`, `Pred.Provenance`, `provenance_seed`, `provenance_ext` wrapper, 11 `BlockRows.*` + 3 `Provenance.*` re-exports) | `Model/Inductive.lean` | None (already proved in `Exports`/`RecRules`/`Provenance`) | S | Routine |
| 19 | `blockPred` (using `canonBlockEv`) | `Model/Inductive.lean` | #17, #18 | S | Routine |
| 20 | `extendBlock`, `extendBlock_rows`, `extendBlock_unsafe`, `extendBlock_safe_shape` | `Model/Inductive.lean` | #19 (`blockRoles_safe_shape` done) | S | Routine |
| 21 | `provenance_block` (using `canonBlockEv`) | `Model/Inductive.lean` | #19 | S | Routine |
| 22 | Merge `model-m1c` + `model-m1c-exports` + `model-wave2` (`Model/Step.lean` `hprov` threading) | `Model/Step.lean`, `Model/Inductive.lean` | #20, #21 | S | Routine |

## Risk-ranked sketch check & concrete decompositions

### Rank 1 (`L`): `backed_of_matched` (`NestedOrdEdgeBacked`)

`zero-graph.md` §5 compresses the entire proof of `backed_of_matched` into one paragraph, and two hidden obstacles make it the hardest remaining lemma in 1c:

1. **No `.noRec` `forallE_inj` / `ind_inj` in Metalean:** `Metalean/Metatheory/Injectivity.lean` proves `TypeEq.forallE_inj` and `Defeq.ind_inj` only for `.all` (via `Semantics.Inversion`), never for `.noRec`. In `NestedOrdEdgeBacked` (`NestedSupported.lean:1140-1180`), `pf.tele` and `pf.indices` live in `P.E.snoc (.inductive I)` and mention `I` through `st₀.params`, so `.all` injectivity in `P.E` does not apply. `TeleEqNoRec` and `NestedTarget.IdxEqNoRec` must therefore be constructed directly from the syntactic exit telescopes and indices.
2. **API catch in `aux_ordChild` (`CtorValidProof.lean:7314, 8537`):** `aux_ordChild` builds `pf.arity`, `pf.tele`, and `pf.indices` directly from `(ev.recFields[rf_idx])`'s exit `(Δ_ev, κ_ev)` via `collapseTele`/`collapseExpr` and `ordToDefAuxRen`, but its existential return type (`∃ pf : NestedPosField ..., (syn.exits ... → pf.target = ...)`) discards those three equations at line 8537. Because `nestedCtorValid` chooses `pf` with `Classical.choose`, downstream lemmas (`backed_of_matched` and `zero_ihChild`) cannot recover how `pf.tele` and `pf.indices` were built unless `aux_ordChild` exposes them.

**Concrete 4-step decomposition:**

- **B1 (`aux_ordChild` data exposure — 3 lines in `CtorValidProof.lean:7314, 8537` + `cert_child_data`):** Add conjuncts to `aux_ordChild`'s existential stating `pf.arity = rf.arity`, `pf.tele = (collapseTele P ev (ordCut ...) rf.tele).renameN ι_ren`, and `pf.indices = fun i => (collapseExpr P ev (ordCut ...) (rf.indices i)).rename (ι_ren.liftN rf.arity)` (all hold by `rfl` at line 8537), and re-expose them as `cert_child_data` on `nestedCtorValid`.
- **B2 (`matchedHead_slot`):** Given `i : Installed P (bev.entry a).η`, `F : FamilyMap gp pos a i`, `a₁ : Fin i.syn.registry.length`, `k := F.famAux a₁`, `c₁`, `fd`, and `matchedHead gp (gp.groupOf a) F.famAux tDom bDom = some (.priv k'.val)`, use `i.roles` (D4/D5) to show `tDom` peels to a sibling `.name sib` or auxiliary `.priv τ'` of `i.syn`, so `i.syn.exits` at `(a₁, c₁, wr_K)` exits recursively at `tgt_K`, yielding an IH slot `f : Fin (st₀.sig.auxCtors a₁ c₁).nIhs` with `(ihFieldPos f).val = fd.val` and `k' = fam (ihTarget f)`.
- **B3 (`specialized_walk_agree`):** Compare `i.syn`'s field-walk at `(a₁, c₁, wr_K)` (producing `ac₁.ihTele f` / `ac₁.ihIndices f` under `i.bev`) against `syn`'s field-walk at `(k, c_k, wr_b)` (producing `pf.tele` / `pf.indices` via B1). Using `PartialRepl.of_replaceBodyAt`, `PartialRepl.step_expose_fwd`, and `PartialRepl.unannotates_fwd` (`PartialRepl.lean:601, 897, 1115`), prove `pf.arity = (st₀.sig.auxCtors a₁ c₁).ihArity f`, binder-by-binder `PartialRepl` between the specialized `i.syn` exit telescope `Δ_K_spec` and `syn`'s exit telescope `Δ_b`, and index-by-index `PartialRepl` between `κ_K_spec` and `κ_b`.
- **B4 (`partialRepl_tele_idx_eq_noRec`):** Lift each `PartialRepl` pair from B3 through `PartialRepl.reads_exists` (`PartialRepl.lean:2201`) in `defAuxEnv` and `unfoldDefAux` to `DefeqNoRec P.E I`, then compose with `ordToDefAuxRen`, `aux_field_exchange_noRec` (`ReplaceTheory.lean:3635`), and `famAux_state` (`ZeroGraph.lean:1288`) to conclude `TeleEqNoRec E₀ I Γ_F Δ_pf Δ_ih` and `NestedTarget.IdxEqNoRec S _ (Γ_F ++ Δ_pf) (.inr k') _ _`.

### Rank 2 (`M`, reduced from `M/L`): `recBacked_of_matched` (`NestedRecEdgeBacked`)

**Proof shortcut — no `PartialRepl` or `defAuxEnv` needed:** Unlike `NestedOrdEdgeBacked`, every term in `NestedRecEdgeBacked` (`NestedSupported.lean:1185-1220`) comes from inductives already installed in `P.E`, lifted by `.step .refl` and substituted with `st₀.params`: `Δ_r` is `st.substTele₂ rfd.tele` and `Δ_ih` is `st₀.substTele₃ ((ac₁.ihTele f).instSelf st₀.head)`. Because `P.wf : EnvWF P.E` holds, `.all` injectivity in `P.E` **does** apply directly:

1. **Slot & target (`~20 lines`):** From `i : Installed P (bev.entry a).η` and `aux_recField_isRec` on `i.bev`, the native recursive field `r` of `aux₁` exits recursively in `i.syn` at `wrRec i.bev a₁ c₁ r`, giving an IH slot `f` with `(ihFieldPos f).val = ctorNfields + r.val`. `cert_rec_key_aux` + `F.key` + `registry_keys_nodup` identify `k' = fam (ihTarget f)`, and `famAux_state` + `sibEntry_state` equate the head and sort of `rfd.target` and `ihTarget f` in `P.E`.
2. **Peel `AuxCtorWF.ihConv` in `P.E` (`~30 lines`):** `P.wf.inductiveWF st₀.head` gives `AuxCtorWF.ihConv` (`Metalean/Typing/Defs.lean:810-821`) in `P.E` under `.all`, equating `Γ_F⁰.get (ihFieldPos f)` (`Ctx.pi (.ind η s ls₁ ps₁ is₁) Δ_r⁰`) with `Ctx.pi (.ind η s ls₂ ps₂ is₂) Δ_ih⁰`. Apply `TypeEq.forallE_inj` (`Injectivity.lean:24`) inductively to get `TeleEq P.E Γ_F⁰ Δ_r⁰ Δ_ih⁰`, then `Defeq.ind_inj` (`Injectivity.lean:34`) + `Defeq.retype` to get index-by-index `Defeq` in `P.E[Γ_F⁰ ++ Δ_r⁰]`.
3. **Lift to `.noRec` and substitute `st₀.params` (`~20 lines`):** Map the `P.E` derivations to `P.E.snoc (.inductive I)` under `.noRec` via `HeadRuleSet.MapsTo (.step .refl) .all .noRec` (same 2-line trick as `ReplaceTheory.lean:3658`), instantiate levels with `st₀.levels`, and substitute `st₀.params` (well-typed in `.noRec` via `st₀.paramsTyping`) to obtain `TeleEqNoRec` and `NestedTarget.IdxEqNoRec` in `st₀.auxFieldCtx a₁ c₁`.

### Rank 3 (`M`): `aux_recField_valid` (step 4) and `zero_ihChild` (`NestedIhChild`)

Two catches connect these two items tightly:

1. **Witness retention in `aux_recField_isRec` (`CtorValid.lean:9242`):** Steps 1–3 of `ctor-valid.md` §3.2 are already proved (`aux_recField_isRec` + `aux_recTarget_matches`); only step 4 (`recTeleNoHere` + `recIdxNoHere`) remains. However, `aux_recField_isRec` existentially discards the `SpecOrigin` / `PartialRepl` walk relating the container's `rfd` to `ev.recFields[f]`'s exit `(Δ_ev, κ_ev)`. Factor `aux_recField_walk` out of `aux_recField_isRec_unpacked` so step 4 can feed that `PartialRepl` directly into `PartialRepl.reads_exists` (`PartialRepl.lean:2201`).
2. **Sketch gap in `zero-graph.md` §6 (`zero_ihChild` recursive branch):** `zero-graph.md` §6 says `zero_ihChild`'s `else` branch follows from `recTeleNoHere` and `recIdxNoHere`. In fact, `NestedCtorValid.{recTeleNoHere, recIdxNoHere}` (`NestedSupported.lean:980-1003`) only assert conversion to *some* existentially quantified predecessor-scoped `t₀`/`r₀`, not to `ac.ihTele f`/`ac.ihIndices f`.

**Unified decomposition (`aux_recField_eq_exit`):**

- **R1 (`aux_recField_walk`):** Factor out of `aux_recField_isRec_unpacked` the `PartialRepl` witness relating the specialized container recursive field `rfd` to `syn`'s recursive exit `(Δ_ev, κ_ev)` at `wrRec bev a c r`.
- **R2 (`aux_recField_eq_exit`):** Via `PartialRepl.reads_exists` in `defAuxEnv` + `unfoldDefAux` + `ordToDefAuxRen`, prove `TeleEqNoRec` and `IdxEqNoRec` from `st.substTele₂ rfd.tele` / `st.substParams₂ (rfd.indices i)` directly to the **collapsed exit** `(collapseTele ... Δ_ev).map (.step .refl)` / `(collapseExpr ... κ_ev).map (.step .refl)`.
- **Discharge `aux_recField_valid` step 4 (`~15 lines`):** Immediate from R2, since collapsed exit terms live in `P.ζ` (mapped by `.step .refl`).
- **Discharge `zero_ihChild` (`NestedIhChild`, `~50 lines`):**
  - *Ordinary branch (`pos.val < ctorNfields`):* `auxIsChild` holds by definition; `pf.target = tgt` by `cert_child_exit`; `pf.arity = ihArity f` is `rfl` via B1 (`cert_child_data`); `TeleEqNoRec` and `IdxEqNoRec` compare the collapsed exit (`cert_child_data`) against `extMap` of the **same** clean exit `(Δ_ev, κ_ev)` (`Block.lean:697-709`) via `aux_field_exchange_noRec` (`ReplaceTheory.lean:3635`).
  - *Recursive branch (`¬ pos.val < ctorNfields`):* target equation from `cert_rec_exit`; `TeleEqNoRec` and `IdxEqNoRec` compose R2 (`aux_recField_eq_exit`, from `rfd` to the collapsed exit) with `aux_field_exchange_noRec` (from the collapsed exit to `ac.ihTele f` / `ac.ihIndices f`).

### Rank 4 (`M`): `no_child_in_group`

**Gap in `zero-graph.md:95` sketch:** The plan sketch claims that `.priv a'` is a replaced occurrence `C ws ps ...` in the specialized container field `s`, and if it is not strictly inside a parameter `param`, then `param` is its head. That overlooks post-`k_exit` β-reduction: when the container's clean walk terminates at an ordinary exit `k_exit = F α` (headed by a parameter local `F`), substituting `ps[F] = fun x => Sib ps₀ ...` creates a β-redex after `k_exit` whose reduction exposes `Sib ps₀ ...` only later in the specialized walk.

**Airtight 3-step proof (reuses existing `SpecOrigin` + `mentions_priv_of_fieldWalk`):**

1. Trace `PartialRepl` along the specialized walk using `SpecOrigin` up to step `k` where `K`'s clean walk stops at its ordinary exit `k_exit` (`Avoid_K k_exit`), giving `PartialRepl ... s_k b_k` where `s_k` is `k_exit` specialized with `gp.groupParams g`.
2. Apply `mentions_priv_of_fieldWalk` (`ZeroGraph.lean:301`) to the remaining walk from `b_k` to `.priv a'`, concluding `b_k.MentionsHd (.priv a'.val)`.
3. By structural induction on `PartialRepl ... s_k b_k`, `.priv a'` came from a `PartialRepl.hit` inside `s_k` whose replaced term has head `.const (.name sib) _` (`sib ∈ gp.groupSibs g`) applied to `gp.groupParams g`. Because `K`'s clean exit `k_exit` mentions no sibling of `K` (D5), that hit either lies strictly inside some `param ∈ gp.groupParams g` (size contradiction, since `param` is a proper subterm of the hit's own argument list `gp.groupParams g`) or has `param` as its head with `param.spine = (.const (.name sib) _, pfx)` and `pfx = (gp.groupParams g).take pfx.length` (size contradiction if `pfx.length = len`, contradicting `hown` if `pfx.length < len`).

### Rank 5 (`M`): `zero_rank_nested`

Beyond the pieces listed in `zero-graph.md` §5 (`familyMap_of_layout`, `famAux_state`, `cert_rec_key_aux`, `backed_of_matched`, `recBacked_of_matched`), the assembly needs two small unlisted helper lemmas:

- `primary_matchedHead_none`: for a primary member `s₁` of an installing step `i`, an ordinary field `fd` of `S (sibEntry gp a s₁)` always has `matchedHead ... tDom bDom = none` (otherwise `tDom` peels to a sibling/auxiliary of `i`, so `i`'s walk exits recursively at `fd`, contradicting D5 that `fd` is ordinary in the container).
- `matchedHead_eq_some_or_none_of_exit`: if `syn.exits` at `(k, c_k, wr_b)` exits at `.priv a'`, then `matchedHead ... tDom bDom` is either `some (.priv a')` or `none` (when `tDom` peels to a sibling/auxiliary whose family image is `a'' ≠ a'`, `bDom` cannot simultaneously peel to `.priv a'`, because `tDom` and `bDom` are related by `PartialRepl` and the walk stops immediately at the neutral head).

With those two helpers plus `F.ordered` (handling the `matchedHead = none` case for both primary and auxiliary members), `zero_rank_nested` is direct assembly.

## Façade (`Model/Inductive.lean`) & branch integration notes

- **Consistent `canonBlockEv` usage:** `Corresp.blockOf_rowsDenote` (`Corresp.lean:4386`) is proved for `bev' := canonBlockEv P b syn hlay hres bev` (`Corresp.lean:3856`), not raw `bev`. Both `blockPred` and `provenance_block` in `Model/Inductive.lean` must pass `bev'` consistently into `blockSig`, `blockOf`, `blockRoles`, `block_wf`, `blockOf_rowsDenote`, `block_supported`, and `Installed`.
- **`provenance_ext` signature mismatch:** `Provenance.provenance_ext` (`Provenance.lean`) takes `hnew : ... → Nonempty (Installed P' η')`, whereas `model-wave2`'s stub in `Model/Inductive.lean` takes `hnew : ... → False` (used by non-inductive steps in `Model/Step.lean`). Keep a 1-line wrapper in `Model/Inductive.lean` (`fun h => False.elim (hnew h)`) or update `Model/Step.lean` when merging `model-m1c` + `model-m1c-exports` into `model-wave2`.
- **Contract parity verified:** all 11 `BlockRows.*` lemmas (`fresh`, `reservedOK`, `kinds`, `not_quotient`, `primary_mem`, `not_axiom`, `flagged_rows`, `row_name_shape`, `recRows`, `nonRec_primary`, `rename`) and all 3 `Provenance.*` wrappers (`former_extra`, `recursor_rules_oriented`, `recursor_head_typed`) on `origin/model-m1c-exports` match `model-wave2`'s `Model/Inductive.lean` signatures cleanly.
