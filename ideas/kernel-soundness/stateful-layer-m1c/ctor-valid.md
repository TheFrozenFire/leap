# Milestone 1c, nested support: container constructor validity (N4 and N5′)

Part of [section 5 of the milestone 1c plan](../stateful-layer-m1c.md). The text has not been compiled. Lean is cited on `origin/model-m1c` at `147c5d8b94`, under `kernel/verification/refinement/theory/` and `kernel/verification/metalean/`.

Fix `P : Pred`, `hprov : P.Provenance` ([provenance.md](provenance.md)), `b : BlockDecl`, `syn : BlockSyn b`, `rs : List Row`, `hlay : BlockLayoutPos P.rows b syn rs`, `bev : BlockEv P b syn`. Set:
- `I := blockOf P b syn bev`, `ι := blockSig P b syn bev`, `p := b.types.length`, `r := syn.registry.length`,
- `S (a : Fin r) : NestedState P.E I := NestedState.ofAux I a`.

Fix an auxiliary entry `a : Fin r`, `st := S a`, `e := bev.entry a`, and a container constructor `c : Fin (e.J.nctors e.sort)`. Write `c_aux : Fin (ctorsOfT syn.outss (p + a.val)) := c.cast (bev.dims_aux_ctors a)`, `perm := (bev.entryDecor a).ctorPerm (.inl e.sort) c`, and `nOrd := (e.J.ctors e.sort c).nfields`. By `hprov` on `e.η` (which is distinct from the private seed by `P.ρ.seedPriv`), let `inst : Installed P e.η` be the installing step `(P₀, b_K, syn_K, rs_K, bev_K, ext)` of container `K`.

This file constructs `nestedCtorValid` (`NestedCtorValid S st c`, with the data field `recTargetIdx` of [metalean-rank.md](metalean-rank.md)) and records the exact key identity tying `recTargetIdx` to `famIdx`.

## 1. Ordinary child predicate (`auxIsChild`) and prefix alignment

```lean
/-- An ordinary positional field `f` of container constructor `(a, c)` is a child iff the
block's expanded field walk at its written position `g := perm.toLean f` exited recursively. -/
def auxIsChild (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) : Bool :=
  let g := ((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c).toLean
    ⟨f.val, by dsimp [IndSig.allCtorArity]; omega⟩
  match syn.exits (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
      (g.cast (bev.dims_aux_nf a c)) with
  | .ordinary => false
  | .recursive _ _ => true
```

By provenance fact D3 ([provenance.md](provenance.md)), `perm` is monotone on ordinary positional fields (`f₁ < f₂ → perm.toLean f₁ < perm.toLean f₂`). Therefore:
1. For any `k ≤ nOrd`, the free IDs `ordIds_b k` of ordinary fields `0..k-1` in `syn.fields (Fin.natAdd p a) c_aux` appear in the exact same order as `ordIds_K k` in `K`'s public constructor `rc.type` (opened at `P_K ++ fields_K`).
2. For any `f : Fin nOrd` and any earlier ordinary field `f' < f` with `auxIsChild … f' = true`, its written position `g' := perm.toLean f'` satisfies `g' < g := perm.toLean f` and `syn.exits … g' = .recursive _ _`, so its free ID lies in `recIdsBeforeT (syn.fields …) (syn.exits …) g.val`. Hence `Indep_I` on any term scoped in `syn.P ++ ordIds_b f ++ args` directly implies `Expr.avoidsVar (childAvoidMask (auxIsChild …) f.val _ _)`.

Define the `defAuxEnv` lift of the ordinary prefix context `st.ctorOrdCtx c k hk`:

```lean
/-- `st.ctorOrdCtx c k hk` lifted to `defAuxEnv` (via `pubEnv`). -/
def defAuxOrdCtx (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Nat) (hk : k ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    Ctx (defAuxSigs P b syn) syn.universes.length 0 (bev.fe.np + k) :=
  let e := bev.entry a
  let prePub := famAxPrefix P.ζ syn.universes.length b.types.length
  let Δ_K := (((P.E.get e.η).block.ctors e.sort c).ordinaryTeleAux k hk)
  (bev.fe.paramsUp b.types.length ++ Ctx.substN e.d k ((Δ_K.map prePub){e.us})).map
    (pubToDefAux P b syn bev).sigs

theorem defAuxOrdCtx_to_ctorOrdCtx :
    primMapCtx P b syn bev (unfoldDefAuxCtx P b syn bev (defAuxOrdCtx P b syn bev a c k hk)) =
      (NestedState.ofAux (blockOf P b syn bev) a).ctorOrdCtx c k hk
```

## 2. N4: Ordinary fields (`ordNonChild`, `ordChild`) and return indices (`targetNoHere`)

Fix an ordinary positional field `f : Fin nOrd` with written position `g := perm.toLean ⟨f.val, _⟩`.

### 2.1 Specializing `K`'s ordinary walk into `defAuxOrdCtx`

From `inst : Installed P e.η` (D5 of [provenance.md](provenance.md)) and [partial-replacement.md](partial-replacement.md) §4 (for `K.nnested > 0`), `K`'s public constructor field `kField_g` has a walk `W_K` (length `m`, via `ExposeStepT P₀.rows` and `peel` with `K`'s gadgets) to `(args_K, tail_K)` where `t_ord := bindRaw false args_K tail_K` satisfies:
- `t_ord.ClosedAt 0` and `ScopedT (P_K ++ ordIds_K f) t_ord`,
- `Reads P.E .all P.ρ kLevels hndK (LocalTele.ofCtx (ordPrefixTele P.E e.η e.sort c f.val)) (localMapT (P_K ++ ordIds_K f) _) t_ord_term ty_ord` (obtained by `reads_collapse_gen` at `P₀`, `ReadsTheory.lean:2533`, then `Reads.map ext`),
- `P.E[ordPrefixTele P.E e.η e.sort c f.val] ⊢ ty_ord ≡ (((P.E.get e.η).block.ctors e.sort c).ordinary f).type typ`.

Let `θ` send `P_K[q] ↦ some (dexprOpenAt syn.P (syn.registry[a].key.abstractedParams[q]))` and `fl` send each container field/binder free ID to the corresponding entry field/binder free ID (fixing `ordIds_K f ↦ ordIds_b f`). Set `spec := specOpen kLevels (syn.registry[a].key.rawLevels.map ULevel.ofRaw) θ fl` ([exposure.md](exposure.md) §4).

```lean
/-- Specialized start and exit terms of container field `g`, linked to the entry's written field `b_0`
by `PartialRepl` and to `st.substParams (ordinary f).type` by `specOpen_reads`. -/
theorem aux_ord_spec_setup :
    let s_0 := spec kField_g
    let b_0 := (syn.fields (Fin.natAdd p a) c_aux)[g.cast (bev.dims_aux_nf a c)].2
    let t_spec := spec t_ord
    PartialRepl syn.P (syn.universes.map .param) syn.registry s_0 b_0 ∧
    ScopedT (syn.P.map Prod.fst ++ ordIds_b f) t_spec ∧
    ∃ ty_spec,
      Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
        syn.universes bev.universes_nodup (LocalTele.ofCtx (defAuxOrdCtx P b syn bev a c f.val f.isLt.le))
        (localMapT (syn.P.map Prod.fst ++ ordIds_b f) _) (t_spec.close bev.priv) ty_spec ∧
      TypeEqNoRec P.E I (st.ctorOrdCtx c f.val f.isLt.le)
        (st.substParams (((P.E.get e.η).block.ctors e.sort c).ordinary f).type)
        (primMap P b syn bev (unfoldDefAux P b syn bev ty_spec))
```

*(Proof: `PartialRepl.of_replaceBodyAt` on `syn.registry[a].specializedCtorBodies[c]` → `syn.outss[p + a][c]` gives `PartialRepl s_0 b_0`; `specOpen_reads` gives the reading `ty_spec` in `defAuxOrdCtx`; `TypeEqR.substitution_congr` (`NestedSupported.lean:625`) + `defAuxOrdCtx_to_ctorOrdCtx` gives the `TypeEqNoRec`.)*

### 2.2 Comparing `K`'s walk against the entry's walk (Subcase A and Subcase B / early stop)

Lift `W_K` (specialized by `specOpen_exposeStepCanon`, `specOpen_unannotates`, `specOpen_peel` into a canonical walk `s_0 → … → (args_s, tail_s)` of length `m` up to `LvlMapEq`) and the entry's walk `W_b` (`FieldWalkAtT` from `BlockLayoutPos`, `b_0 → (args_b, tail_b)` with exit `exit_b`) via `exposeStepT_to_canon` ([exposure.md](exposure.md) §1).

Because `ExposeStepCanon` is deterministic (`exposeStepCanon_det`), `.pi` is never an `ExposeStepCanon` redex (`exposeStepCanon_not_pi`), and `PartialRepl.step_expose_fwd` matches every `ExposeStepCanon` step of `s_0` on `b_0`, induction on `m` yields an exact dichotomy:

- **Subcase A (`W_b` reaches or passes step `m`):**
  `args_b = args_b1 ++ args_b2` (`args_b1.length = args_s.length`), with:
  1. For each `i < args_s.length`, `args_b1[i].2` is `Avoid_I ∧ Indep_I`, and `PartialRepl` + `reads_unannotates` + `PartialRepl.reads_exists` in `defAuxEnv` equate `args_s[i].2` and `args_b1[i].2` (`TypeEq` over `defAuxOrdCtx ++ args_b1.take i`, even if `K`'s gadget lists differ from `syn`'s!).
  2. At step `m`, `b_m` satisfies `OpenTermH.LvlMapEq b_m_canon b_m` and `PartialRepl syn.P (syn.universes.map .param) syn.registry tail_s b_m_canon`.
  3. By `PartialRepl.scoped`, `b_m_canon` is `ScopedT (syn.P ++ ordIds_b f ++ args_b1.map Prod.fst)` (**zero** recursive locals from `recIdsBeforeT`!).
  4. By `PartialRepl.reads_exists` in `defAuxEnv`, `b_m_canon` reads as `e_bm` in `defAuxOrdCtx ++ args_b1` with `TypeEq` to `tail_s`'s reading.
  5. Running the tail walk `b_m → (args_b2, tail_b)` via `reads_exposeStepCanon` + `reads_unannotates` in `defAuxEnv` over `defAuxOrdCtx ++ args_b1` reaches `tail_b_canon` (`LvlMapEq tail_b_canon tail_b`) with `TypeEq` to `Ctx.pi e_tail_canon args_b2_tele`:
     - **`exit_b = .ordinary` (`auxIsChild … f = false`):** `args_b1`, `args_b2`, and `tail_b_canon` are all `Avoid_I ∧ Indep_I`; `defAux_reads_reflect_base` reflects `Ctx.pi e_tail_canon (args_b1 ++ args_b2)` to `ty₀ : Expr P.ζ ι.nlevels (ι.nparams + f.val)` avoiding `childAvoidMask`, and `defAux_to_noRec` gives `NestedCtorValid.ordNonChild`.
     - **`exit_b = .recursive tgt indices` (`auxIsChild … f = true`):** `args_b1 ++ args_b2` reflect via `defAux_reads_reflect_base` to `tele : Ctx P.ζ` satisfying `TeleAvoidsChild`, `indices_canon` reflect to `indices₀ : Fin (NestedTarget.nindices S tgt) → Expr P.ζ`, and `defAux_to_noRec` maps `famAxHead (.inl s')` / `defAuxHead k'` directly to `NestedTarget.sortExpr S f.val arity tgt indices₀` (by `famIndTerm_apps_defeqNoRec` and `restoreTerm` β-reduction), giving `NestedPosField.conv`.

- **Subcase B (`W_b` stops strictly early at step `j < m`, at `b_j` with `FieldWalkT.done`):**
  1. `exit_b = .recursive` is impossible at `j < m`: at `j < m`, `K`'s step is either `expose` (`s_j` and `b_j` have head `.lam`, `.letE`, or a `.definition` in `P.rows`) or `peel` (`b_j = .pi _ _`), none of which can have spine head `.name (b.types[s'])` (fresh) or `.priv k'`.
  2. Therefore `exit_b = .ordinary` (`auxIsChild … f = false`) and `Avoid_I b_j ∧ Indep_I b_j`.
  3. Because `ExposeStepCanon P.rows` (β/ζ/δ at rows in `P.rows`, whose bodies mention no `b.types`, no `.priv`, and no free variables) and `UnannotatesT` / `peel` preserve `Avoid_I ∧ Indep_I`, running the remaining `m - j` steps of `K`'s walk on `b_j` yields peeled domains `args_b_rem` and body `b_m` all satisfying `Avoid_I ∧ Indep_I` and `PartialRepl`-related to `args_s.drop j` and `tail_s`.
  4. By `PartialRepl.eq_of_no_priv`, `b_m = tail_s` and `args_b_rem = args_s.drop j` (so `tail_s` and `args_s.drop j` are `Avoid_I ∧ Indep_I`). For the earlier peeled binders `i < j`, `args_b[i].2` is already `Avoid_I ∧ Indep_I` (from `W_b`'s `peel`) and `TypeEq`-convertible to `args_s[i].2` in `defAuxEnv` (even when `K`'s binary gadget list differs from `syn`'s).
  5. Thus `t_clean := OpenTermH.bindRaw false (args_b ++ args_s.drop j) tail_s` is `Avoid_I ∧ Indep_I` and `ScopedT (syn.P ++ ordIds_b f)`, reflects via `defAux_reads_reflect_base` to `ty₀ : Expr P.ζ` avoiding `childAvoidMask`, and `defAux_to_noRec` gives `NestedCtorValid.ordNonChild`.

### 2.3 Universe bound for ordinary children (`NestedPosField.teleSmall`)

```lean
theorem aux_ordChild_teleSmall
    (f : Fin nOrd) (his : auxIsChild P b syn bev a c f = true)
    (pf : NestedPosField S st c (auxIsChild P b syn bev a c) f)
    (hconv : TypeEqNoRec P.E I (st.ctorOrdCtx c f.val f.isLt.le)
      (st.substParams (((P.E.get e.η).block.ctors e.sort c).ordinary f).type)
      (Ctx.pi (NestedTarget.sortExpr S f.val pf.arity pf.target pf.indices)
        (pf.tele.map (.step .refl)))) :
    TeleWFNoRec P.E I I.LevelOK (st.ctorOrdCtx c f.val f.isLt.le) (pf.tele.map (.step .refl))
```

*Proof:*
- By `EntryEv.level_eq`, `(P.E.get e.η).block.level{e.us} = I.level`.
- If `(P.E.get e.η).block.level = .zero`, then `I.level = .zero` and `Inductive.levelOK_of_zero` discharges `I.LevelOK` for every binder.
- Otherwise, `P.denotes.reads` (`Model/Pred.lean:160-165`) gives `u_f := ((P.E.get e.η).block.ctors e.sort c).ordinary f |>.level ≤ (P.E.get e.η).block.level`, hence `u_f{e.us} ≤ I.level`.
- In `hconv`, the LHS has unique sort `.sort (u_f{e.us})`, and the inner body `NestedTarget.sortExpr S f.val pf.arity pf.target pf.indices` has unique sort `.sort I.level` (for `target = .inl s'` by definition, and for `target = .inr k'` by `(bev.entry k').level_eq`).
- By iterated `forallE` / `sort` typing inversion in `E' := P.E.snoc (.inductive I)` at `.noRec`, every binder level `u_j` of `pf.tele` satisfies `Level.imax u_j I.level ≤ u_f{e.us} ≤ I.level`, i.e. `I.LevelOK u_j`.

### 2.4 Return indices (`NestedCtorValid.targetNoHere`)

```lean
theorem aux_targetNoHere (i : Fin (e.J.nindices e.sort)) :
    ∃ (ti₀ : Expr P.ζ ι.nlevels (ι.nparams + nOrd))
      (T : Expr (P.ζ.snoc (.inductive ι)) ι.nlevels (ι.nparams + nOrd)),
      DefeqNoRec P.E I (st.ctorOrdCtx c nOrd le_rfl)
        (st.substParams (((P.E.get e.η).block.ctors e.sort c).targetIndices i))
        (ti₀.map (.step .refl)) T
```

*Proof:* By D5 of [provenance.md](provenance.md) and [partial-replacement.md](partial-replacement.md) §4, `K`'s public return term has spine `(.const (.name all_K[e.sort]) kLevels, vars P_K ++ retIdx_K)` where `retIdx_K[i]` is `ScopedT (P_K ++ ordIds_K nOrd)` and reads in `ordPrefixTele nOrd` as `targetIndices i`. Specializing via `specOpen_reads` gives `retIdx_s[i]` reading as `st.substParams (targetIndices i)` in `defAuxOrdCtx nOrd`. `ReplaceBodyAt` hits `spec(ret_K)` at the root with `.priv a`, so `PartialRepl` yields `List.Forall₂ PartialRepl retIdx_s idx_b`, where `idx_b` are the `Avoid_I` return indices of `syn.ret (Fin.natAdd p a) c_aux` (`BlockLayoutPos`, `Layout.lean:424-431`). By `PartialRepl.eq_of_no_priv`, `retIdx_s = idx_b`, so `retIdx_s[i]` is `Avoid_I` and reflects via `defAux_reads_reflect_base` + `defAux_to_noRec` to `ti₀`.

## 3. N5′: Native recursive fields (`recTargetIdx`, `recTargetMatch`, `recTeleNoHere`, `recIdxNoHere`)

Fix a native recursive field `r_f : Fin (e.J.ctors e.sort c).nrecFields` at written position `g := perm.toLean ⟨nOrd + r_f.val, _⟩`. Let `rfd := ((P.E.get e.η).block.ctors e.sort c).recursive r_f` and `tgt_K := (e.J.ctors e.sort c).recursiveTarget r_f : e.J.SortIdx`.

### 3.1 Target key specification (`auxRecTargetKey`)

From `inst : Installed P e.η` (D4–D5 of [provenance.md](provenance.md)) and [partial-replacement.md](partial-replacement.md) §4:
- **Case 1 (`tgt_K = .inl s'`):** `K`'s public field `kField_g` walks in `m` steps to `(args_K, tail_K)` with `tail_K.spine = (.const (.name all_K[s']) kLevels, vars P_K ++ idx_K)`. Specializing gives `tail_s.spine = (.const (.name all_K[s']) us_a, ps_a ++ idx_s)` with expected target key:
  `tgtKey := ⟨all_K[s'], s'.val, key_a.rawLevels, key_a.abstractedParams⟩`.
- **Case 2 (`tgt_K = .inr a₁`, only when `e.J.nnested > 0`):** by [partial-replacement.md](partial-replacement.md) §4 (item 3), `K`'s public field `kField_g` walks in `m` steps to `(args_K, tail_K)` with `tail_K.spine = (.const (.name tk.containerOcc) (tk.rawLevels.map ofRaw), ps_K_a₁ ++ idx_K)`, where `tk := syn_K.registry[a₁].key`. Specializing gives `tail_s.spine = (.const (.name tk.containerOcc) us₁_spec, ps₁_spec ++ idx_s)` with expected target key:
  `tgtKey := ⟨tk.containerOcc, tk.containerSort, us₁_raw, ps₁_dexpr⟩`
  where `tk.rawLevels.mapM (fun u => (univCopy kLevels key_a.rawLevels u).map (·.1)) = some us₁_raw` and `tk.abstractedParams.mapM (fun q => (DExpr.copyLevels kLevels key_a.rawLevels q).map (DExpr.instTerms key_a.abstractedParams 0)) = some ps₁_dexpr`.

In **both** cases:
1. `args_K` and `idx_K` are scoped in `P_K ++ ordIds_K nOrd` (and `args_K`), reading as `rfd.tele` and `(rfd.indices i).instSelf e.η` in `ordPrefixTele nOrd`.
2. At least one parameter tree in `tgtKey.abstractedParams` syntactically mentions a primary former of `b.types`:
   - In Case 1: induction on `ReplaceQueueAt` shows no `ent.key.abstractedParams` contains `.priv`, so `ContainerHit` on `a` forces some `d ∈ key_a.abstractedParams` to mention `b.types`.
   - In Case 2: `ContainerHit` in `syn_K` forces some `d ∈ tk.abstractedParams` to mention `all_K`; by `UniformOccsOK` of `inst.layout`, every occurrence of `all_K` in `syn_K` is applied to all `K.nparams` parameters, so `DExpr.instTerms key_a.abstractedParams 0` substitutes every `d' ∈ key_a.abstractedParams` into `ps₁_dexpr`, making `ps₁_dexpr` mention `b.types`.

### 3.2 Exact theorem (data target + match + key + no-here telescope/indices)

```lean
/-- For every native recursive field `r_f` of container constructor `(a, c)`:
the block's field walk at its written position `g` MUST exit recursively at some entry `k' : Fin r`
whose registry key equals `tgtKey` literally, matching `st.fam tgt_K`,
with `Avoid_I ∧ Indep_I` binder telescope and indices reflecting to `P.E`. -/
theorem aux_recField_valid
    (r_f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields) :
    let g := ((bev.entryDecor a).ctorPerm (.inl e.sort) c).toLean
      ⟨nOrd + r_f.val, by dsimp [IndSig.allCtorArity]; omega⟩
    let g_aux := g.cast (bev.dims_aux_nf a c)
    ∃ (k' : Fin syn.registry.length) (idx_b : List OpenTerm),
      syn.exits (Fin.natAdd p a) c_aux g_aux = .recursive (.inr k') idx_b ∧
      -- Exact literal key match (giving `cert_rec_key_sibling` & `cert_rec_key_aux` in `zero-graph.md`!):
      (syn.registry[k']).key = tgtKey ∧
      -- `NestedRecTargetMatches`:
      NestedRecTargetMatches S st c r_f k' ∧
      -- `recTeleNoHere`:
      (∀ j : Fin ((e.J.ctors e.sort c).recursiveArity r_f),
        ∃ b₀ : Expr P.ζ ι.nlevels (ι.nparams + nOrd + j.val),
          TypeEqNoRec P.E I
            (st.ctorOrdCtx c nOrd le_rfl ++
              st.substTele₂ (rfd.tele.take j.val j.isLt.le))
            (st.substParams₂ (rfd.tele.proj j))
            (b₀.map (.step .refl)) ∧
          b₀.avoidsVar (childAvoidMask (auxIsChild P b syn bev a c) nOrd j.val le_rfl)) ∧
      -- `recIdxNoHere`:
      (∀ i : Fin (e.J.allNindices tgt_K),
        ∃ (r₀ : Expr P.ζ ι.nlevels (ι.nparams + nOrd + (e.J.ctors e.sort c).recursiveArity r_f))
          (T : Expr (P.ζ.snoc (.inductive ι)) ι.nlevels
            (ι.nparams + nOrd + (e.J.ctors e.sort c).recursiveArity r_f)),
          DefeqNoRec P.E I
            (st.ctorOrdCtx c nOrd le_rfl ++ st.substTele₂ rfd.tele)
            (st.substParams₂ ((rfd.indices i).instSelf e.η))
            (r₀.map (.step .refl)) T)
```

*Proof outline:*
1. **The entry's walk `W_b` on `b_0` cannot stop strictly before step `m`:**
   - Not `.recursive` at `j < m` (`b_j` has head `.lam`/`.letE`/`.definition`/`.pi`).
   - Not `.ordinary` at `j < m`: if `Avoid_I b_j`, stepping the remaining `m - j` steps of `K`'s walk gives `Avoid_I b_m`, so `PartialRepl.eq_of_no_priv` gives `b_m = tail_s`, contradicting that `tgtKey.abstractedParams` mentions `b.types` (§3.1 item 2).
2. **At step `m`, `PartialRepl tail_s b_m_canon` MUST be `PartialRepl.hit` at some `k' : Fin r`:**
   - If structural `PartialRepl.app` held at the root, `b_m_canon` would be headed by the predecessor `.former` `tgtKey.containerOcc ∈ P.rows` (neutral for `ExposeStepCanon`, not `.pi`, not in `b.types`, not `.priv`), forcing `W_b` to stop at `b_m` where `.recursive` fails (wrong head) and `.ordinary` fails (either `ps_b` mentions `.priv`, or `ps_b = ps_tgt` mentions `b.types`).
   - Thus `PartialRepl.hit` fires at the root of `tail_s` for some `k' : Fin r`: `b_m_canon.spine = (.const (.priv k'.val) lsB, OpenTermH.vars syn.P ++ idx_b_canon)`, forcing `W_b` to exit `.recursive (.inr k') idx_b` at `b_m`. Moreover, in Case 1 `UniformOccsOK` of `inst.layout` (`Layout.lean:206-210`) forces `all_K[s']` in `K`'s stored constructor to carry exact universe arguments `kLevels.map ULevel.param`, so `DExpr.copyLevels kLevels key_a.rawLevels` produces `key_a.rawLevels` literally (and in Case 2 `univCopy` produces `us₁_raw` literally); since `ReplaceBodyAt` ran on `specializedCtorBodies[c]` prior to `FieldWalkT`, `(syn.registry[k']).key = tgtKey` literally!
3. **`NestedRecTargetMatches`:** from the key match, `S k'` and `st.fam tgt_K` share head and sort (by D2/D4 of [provenance.md](provenance.md)), levels (by `Level.ext` + `univCopy_denotes`, `ReadsTheory.lean:890`), and `DefeqNoRec`-convertible parameters (by `reads_copyLevels` + `reads_instTerms` + `reads_unique_defeq_ctx` + `primMap`).
4. **`recTeleNoHere` and `recIdxNoHere`:** `args_b` (length `rfd.arity`) are `Avoid_I ∧ Indep_I` and `TypeEq`-equal to `args_s` in `defAuxEnv` over `defAuxOrdCtx nOrd`; `idx_b` are `Avoid_I`, so `PartialRepl.eq_of_no_priv` gives `idx_s = idx_b_canon`; `defAux_reads_reflect_base` + `defAux_to_noRec` reflect both to `b₀` and `r₀` in `P.E`.

### 3.3 Data field `recTargetIdx`

Define `recTargetIdx r_f : Fin r` directly from `syn.exits (Fin.natAdd p a) c_aux g_aux`:
```lean
def auxRecTargetIdx (r_f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields) :
    Fin syn.registry.length :=
  let g := ((bev.entryDecor a).ctorPerm (.inl e.sort) c).toLean
    ⟨nOrd + r_f.val, by dsimp [IndSig.allCtorArity]; omega⟩
  match h : syn.exits (Fin.natAdd p a) c_aux (g.cast (bev.dims_aux_nf a c)) with
  | .recursive (.inr k') _ => k'
  | _ => (aux_recField_valid … r_f).choose   -- unreachable branch, eliminated by `h` vs `aux_recField_valid`
```
(No `Classical.choose` in the reachable branch: `auxRecTargetIdx r_f = k'` definitionally whenever `syn.exits … g_aux = .recursive (.inr k') _`, so `NestedIhChild`'s `hc.recTargetIdx r_k = auxIdx a'` and `NestedZeroGraph`'s `hc.recTargetIdx r_k = famIdx k₀ tgt_K` both reduce directly to key uniqueness in [zero-graph.md](zero-graph.md)!)

## 4. Exported constructor-validity witness (`nestedCtorValid`) and exit/key projections

Assembling §1 (`auxIsChild`), §2 (`ordNonChild`, `ordChild` + `aux_ordChild_teleSmall`, `aux_targetNoHere`), and §3 (`aux_recField_valid`, `auxRecTargetIdx`) gives the exact witness consumed by `nestedStateValid₀` in [primary-states.md](primary-states.md) and the four projection lemmas consumed by [zero-graph.md](zero-graph.md) §1 and §5:

```lean
noncomputable def nestedCtorValid {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn)
    (hprov : P.Provenance)
    (a : Fin syn.registry.length)
    (c : Fin ((nestedStates P b syn bev a).sig.nctors (nestedStates P b syn bev a).sort)) :
    NestedCtorValid (nestedStates P b syn bev) (nestedStates P b syn bev a) c

/-- Written field index of positional ordinary field `fd`. -/
def wr (a : Fin r) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (fd : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    Fin (syn.fields (Fin.natAdd p a) (c.cast (bev.dims_aux_ctors a))).length :=
  (((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c).toLean
    ⟨fd.val, by dsimp [IndSig.allCtorArity]; omega⟩).cast (bev.dims_aux_nf a c)

/-- Written field index of positional native recursive field `f`. -/
def wrRec (a : Fin r) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields) :
    Fin (syn.fields (Fin.natAdd p a) (c.cast (bev.dims_aux_ctors a))).length :=
  (((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c).toLean
    ⟨((bev.entry a).J.ctors (bev.entry a).sort c).nfields + f.val,
      by dsimp [IndSig.allCtorArity]; omega⟩).cast (bev.dims_aux_nf a c)

/-- A child edge is a recursive exit of the entry's written field, at the same target. -/
theorem cert_child_exit (a : Fin r) (c) (fd)
    (his : (nestedCtorValid hlay bev hprov a c).isChild fd = true) (a' : Fin r)
    (htgt : ((nestedCtorValid hlay bev hprov a c).ordChild fd his).target = .inr a') :
    ∃ idx, syn.exits (Fin.natAdd p a) (c.cast (bev.dims_aux_ctors a)) (wr a c fd) =
      .recursive (.inr a') idx

/-- A native recursive field's target entry is the recursive exit of its written field. -/
theorem cert_rec_exit (a : Fin r) (c)
    (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields) :
    ∃ idx, syn.exits (Fin.natAdd p a) (c.cast (bev.dims_aux_ctors a)) (wrRec a c f) =
      .recursive (.inr ((nestedCtorValid hlay bev hprov a c).recTargetIdx f)) idx

/-- Exact registry key of a native recursive field's target when targeting a container sibling. -/
theorem cert_rec_key_sibling (a : Fin r) (c) (f) (s' : Fin (bev.entry a).J.nsorts)
    (ht : ((bev.entry a).J.ctors (bev.entry a).sort c).recursiveTarget f = .inl s') :
    let key := (syn.registry[a]).key
    let key' := (syn.registry[(nestedCtorValid hlay bev hprov a c).recTargetIdx f]).key
    key'.containerSort = s'.val ∧ key'.rawLevels = key.rawLevels ∧
      key'.abstractedParams = key.abstractedParams

/-- Exact registry key of a native recursive field's target when targeting a container auxiliary `a₁`
(with `inst : Installed P (bev.entry a).η` and `tk := inst.syn.registry[a₁.cast …].key`). -/
theorem cert_rec_key_aux_spec (a : Fin r) (c) (f) (a₁ : Fin (bev.entry a).J.nnested)
    (ht : ((bev.entry a).J.ctors (bev.entry a).sort c).recursiveTarget f = .inr a₁)
    (inst : Installed P (bev.entry a).η) :
    let key := (syn.registry[a]).key
    let tk := (inst.syn.registry[a₁.cast (by rw [← inst.sig_eq]; rfl)]).key
    let key' := (syn.registry[(nestedCtorValid hlay bev hprov a c).recTargetIdx f]).key
    key'.containerOcc = tk.containerOcc ∧
    key'.containerSort = tk.containerSort ∧
    (∃ ls', tk.rawLevels.mapM
        (fun u => (univCopy inst.syn.universes key.rawLevels u).map (·.1)) = some ls' ∧
      key'.rawLevels = ls') ∧
    (∃ ps', tk.abstractedParams.mapM (fun q =>
        (DExpr.copyLevels inst.syn.universes key.rawLevels q).map
          (DExpr.instTerms key.abstractedParams 0)) = some ps' ∧
      key'.abstractedParams = ps')
```

*(Note: `cert_rec_key_aux` in [zero-graph.md](zero-graph.md) §5 follows in 3 lines from `cert_rec_key_aux_spec`, `template_is_installing_run` (`tReg = inst.syn.registry`, `tLevels = inst.syn.universes`), `famAux`'s key equations, and `registry_keys_nodup`!)*
