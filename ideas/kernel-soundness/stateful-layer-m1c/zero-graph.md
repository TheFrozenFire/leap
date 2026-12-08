# Milestone 1c, nested support: the zero graph and the assembly

Part of [section 5 of the milestone 1c plan](../stateful-layer-m1c.md). Lean is cited on `origin/model-m1c` at `147c5d8b94`, under `kernel/verification/refinement/theory/Model/Inductive/` unless a path says otherwise. The text has not been compiled.

Throughout: `(P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (hprov : P.Provenance)`, `I := blockOf P b syn bev`, `ι := blockSig P b syn bev`, `p := b.types.length`, `r := syn.registry.length` (so `ι.nnested = r` by `rfl`, `Block.lean:386`), `S := nestedStates P b syn bev`, `hvalid a := nestedStateValid₀ P b syn bev hlay hprov a`, `haux := nestedStates_haux P b syn bev` ([primary-states.md](primary-states.md)), `cert a c := (hvalid a).ctors c` (which is `nestedCtorValid` of [ctor-valid.md](ctor-valid.md)). The target is `NestedZeroGraph S id hvalid haux` in the form of [metalean-rank.md](metalean-rank.md).

## 1. What this file takes from ctor-valid.md

The certificate is data, and the zero graph speaks about its fields. Four facts tie them to the layout; each is proved where the certificate is built.

```lean
/-- A child edge is a recursive exit of the entry's written field, at the same target. -/
theorem cert_child_exit (a : Fin r) (c) (fd) (his : (cert a c).isChild fd = true) (a' : Fin r)
    (htgt : ((cert a c).ordChild fd his).target = .inr a') :
    ∃ idx, syn.exits (Fin.natAdd p a) (c.cast (bev.dims_aux_ctors a)) (wr a c fd) = .recursive (.inr a') idx
/-- A native recursive field's target entry is the recursive exit of its written field. -/
theorem cert_rec_exit (a : Fin r) (c) (f : Fin (((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields)) :
    ∃ idx, syn.exits (Fin.natAdd p a) (c.cast (bev.dims_aux_ctors a)) (wrRec a c f) =
      .recursive (.inr ((cert a c).recTargetIdx f)) idx
/-- The key of a native recursive field's target, when the target is a sibling of the container. -/
theorem cert_rec_key_sibling (a : Fin r) (c) (f) (s' : Fin (bev.entry a).J.nsorts)
    (ht : ((bev.entry a).J.ctors (bev.entry a).sort c).recursiveTarget f = .inl s') :
    let key := (syn.registry[a]).key
    let key' := (syn.registry[(cert a c).recTargetIdx f]).key
    key'.containerSort = s'.val ∧ key'.rawLevels = key.rawLevels ∧ key'.abstractedParams = key.abstractedParams
```

`wr a c fd` and `wrRec a c f` are the written positions of a positional ordinary and a positional recursive field (`(bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c` applied by `toLean`, cast by `bev.dims_aux_nf a c`). The fourth fact, for a target that is an auxiliary of a nested container, is `cert_rec_key_aux` in section 4, because it is stated with the template.

## 2. Facts about the registry and its groups

```lean
theorem registry_keys_nodup : (syn.registry.map (·.key)).Nodup
/-- A recursive exit to an auxiliary mentions it in that field's domain of the expanded constructor. -/
theorem exit_mentions_priv {a : Fin r} {c} {g} {a' : Fin r} {idx}
    (h : syn.exits (Fin.natAdd p a) c g = .recursive (.inr a') idx) :
    ∃ ct dom, (syn.outss[p + a.val]?.bind (·[c.val]?)) = some ct ∧ DExpr.piDomainAt ct g.val = some dom ∧
      dom.Mentions (fun hd => hd = .priv a'.val) (fun _ _ => False)
/-- The container of an entry, read off its group. -/
theorem group_of_entry (gp : GroupPartition P.rows syn.registry) (a : Fin r) :
    (gp.groupSibs (gp.groupOf a)).length = (bev.entry a).J.nsorts ∧
    gp.groupNested (gp.groupOf a) = (bev.entry a).J.nnested ∧
    ((bev.entry a).sort).val = (syn.registry[a]).key.containerSort
```

`registry_keys_nodup`: `ReplaceBodyAt.allocate` requires the key absent (`SessionTheory/DiscoverRun.lean:274-277`), and the siblings of one allocation differ in `containerSort`. `exit_mentions_priv` is N5′: by induction on `FieldWalkT`, a step of `ExposeStepT` produces a term whose heads are among those of its source and of a definition of `P.rows`, and no row mentions a private head; the field's opened domain is the `g`-th `Π` domain of the expanded root, which is `syn.outss[p + a][c]` under the parameters (`Layout.lean:397-404`). `group_of_entry`: `entriesOK` gives the row of the entry's container with sibling list `groupSibs g` and nested count `groupNested g`; `EntryReadsT` gives its coordinate `.ind (bev.entry a).η (bev.entry a).sort`; then `RowReadsT`'s `all.length = ι.nsorts` (`Model/Pred.lean:148`), `Installed.nested_count` and, with the `occ` field, `Installed.sibling_coords` and `Roles.coordInj` ([provenance.md](provenance.md), [layout.md](layout.md)).

## 3. The family map and the rank

Fix a partition `gp` and positions `pos`. For an all-ordinary registry they are those of `GroupOrderOK`; when some container is nested they are those of `ZeroCheckNestedOK`.

```lean
/-- The entry of `a`'s group at sibling sort `s₁`. -/
noncomputable def sibEntry (gp : GroupPartition P.rows syn.registry) (a : Fin r)
    (s₁ : Fin (bev.entry a).J.nsorts) : Fin r :=
  Classical.choose (gp.complete (gp.groupOf a) (s₁.cast (group_of_entry … gp a).1.symm))

theorem sibEntry_self (gp) (a : Fin r) : sibEntry … gp a (bev.entry a).sort = a
theorem sibEntry_state (gp) (a : Fin r) (s₁ : Fin (bev.entry a).J.nsorts) :
    StateEqNoRec P.E I (S (sibEntry … gp a s₁)) ((S a).fam (.inl s₁))
theorem sibEntry_recTarget (gp) (a : Fin r) (s₁) (c) (f) (s' : Fin (bev.entry a).J.nsorts)
    (ht : ((bev.entry a).J.ctors s₁ c).recursiveTarget f = .inl s') :
    (cert (sibEntry … gp a s₁) c').recTargetIdx f' = sibEntry … gp a s'
```

(`c'`, `f'` are `c`, `f` cast along `sibEntry_state`, as in the rank clause.) `sibEntry_self`: the chosen entry and `a` are in one group at one sort, so by `entriesOK` and `occ` they have one key, and keys are distinct. `sibEntry_state`: head and sort by `Installed.sibling_coords`; levels by `ULevel.Denotes.det` (`Model/Reads.lean:107`) on equal raw levels; parameters are two readings of the same trees, convertible by `reads_unique_defeq_ctx` (`ReadsTheory.lean:499`) and then `primMap`. `sibEntry_recTarget`: `cert_rec_key_sibling`, `whole`, and distinct keys.

```lean
def groupRank (gp : GroupPartition P.rows syn.registry) (pos : Fin gp.ngroups → Nat) (a : Fin r) : Nat :=
  pos (gp.groupOf a)
```

## 4. All containers ordinary

```lean
/-- An ordinary field of an ordinary container does not point into its own group. -/
theorem no_child_in_group (gp : GroupPartition P.rows syn.registry)
    (hown : ∀ g : Fin gp.ngroups, gp.groupNested g = 0 → ∀ param ∈ gp.groupParams g,
      match param.spine with
      | (.const (.name sib) _, pfx) => sib ∈ gp.groupSibs g → pfx.length < (gp.groupParams g).length →
          pfx ≠ (gp.groupParams g).take pfx.length
      | _ => True)
    (a : Fin r) (hord : (bev.entry a).J.nnested = 0) (c) (fd) (his : (cert a c).isChild fd = true)
    (a' : Fin r) (htgt : ((cert a c).ordChild fd his).target = .inr a') :
    gp.groupOf a' ≠ gp.groupOf a

theorem zero_rank_ordinary (hord : ∀ a : Fin r, (bev.entry a).J.nnested = 0) :
    ∃ (famIdx : (k₀ : Fin r) → (S k₀).sig.SortIdx → Fin r) (rank : Fin r → Nat)
      (hstate : ∀ k₀ t, StateEqNoRec P.E I (S (famIdx k₀ t)) ((S k₀).fam t)),
      (∀ k₀, famIdx k₀ (.inl (S k₀).sort) = k₀) ∧ ∀ k₀, RankAt S hvalid famIdx rank hstate k₀
```

`RankAt … k₀` abbreviates the two-clause body of `rank` in [metalean-rank.md](metalean-rank.md) §3 at `k₀`. `hown` is the first conjunct of `GroupOrderOK` (`Layout.lean:258-264`).

*Proof of `no_child_in_group`.* Suppose the edge stays in the group. By `cert_child_exit` the entry's field exits at `.priv a'`, and by the correspondence of [partial-replacement.md](partial-replacement.md) that private head is a replaced occurrence `C ws ps …` of the specialized container field whose key is `a'`'s, so `C` is a sibling of the container and `ps` are the group's parameters. The container's field is ordinary, so its clean exit mentions no sibling (provenance, D5); the occurrence therefore lies in, or is headed by, a parameter tree substituted for a parameter local. If it is a proper subterm of a parameter `param`, then `param` is one of `ps`, itself a proper subterm of the occurrence: a tree would be smaller than itself. If the parameter is its head, `param.spine = (.const (.name sib) _, pfx)` and the occurrence is `param` applied to further arguments, so `pfx` is a prefix of the group's parameters; with `pfx.length = (gp.groupParams g).length` it is again a subterm of itself, and with fewer it contradicts `hown`. ∎

*Proof of `zero_rank_ordinary`.* `famIdx a (.inl s₁) := sibEntry … gp a s₁`; a sort `.inr a₁` does not exist, because `(S a).sig.nnested = 0`. `rank := groupRank gp pos`. The self law is `sibEntry_self`, the state law `sibEntry_state`, the recursive-target law `sibEntry_recTarget` (every target is `.inl`). For a child edge of `k := sibEntry … gp a s₁` to `a'`: `cert_child_exit` and `exit_mentions_priv` give `MentionsPriv syn.outss p k.val a'.val`; `no_child_in_group` gives different groups, both ordinary by `group_of_entry`; the second conjunct of `GroupOrderOK` (`Layout.lean:265-269`) gives `pos (gp.groupOf a') < pos (gp.groupOf k)`, and `gp.groupOf k = gp.groupOf a`. The auxiliary clause is vacuous. ∎

## 5. Some container nested

Under `hnest : ∃ a : Fin r, 0 < (bev.entry a).J.nnested` and zero capability, `ZeroCheckNestedOK` (with the clause of [layout.md](layout.md) §2) gives `gp`, `pos` and, for each group `g`, a template `(tContainers, tSeeds, tOutss, tReg, tParams, tLevels)` with `famAux : Fin tReg.length → Fin r`.

```lean
/-- The template of a group is the installing run of its container. -/
theorem template_is_installing_run (a : Fin r) (i : Installed P (bev.entry a).η)
    {tContainers tSeeds tOutss tReg tParams tLevels}
    (ht : (the template clauses of ZeroCheckNestedOK at gp.groupOf a)) :
    tSeeds = i.syn.seeds.map (·.map (DExpr.rename …)) ∧ tOutss = … ∧ tReg = …
```

This statement is not yet exact: the installing step's names and the block's differ by the renaming `i.ext` induces on rows, and the three right-hand sides are `i.syn.seeds`, `i.syn.outss`, `i.syn.registry` under it. What it gives, and what the rest of this section uses, is exact:

```lean
theorem template_reg_length (a : Fin r) … : tReg.length = (bev.entry a).J.nnested
theorem famAux_state (a : Fin r) … (a₁ : Fin (bev.entry a).J.nnested) :
    StateEqNoRec P.E I (S (famAux (a₁.cast (template_reg_length …).symm))) ((S a).fam (.inr a₁))
/-- The target of a native recursive field that is an auxiliary of the container is its family image. -/
theorem cert_rec_key_aux (a : Fin r) (s₁) (c) (f) (a₁ : Fin (bev.entry a).J.nnested)
    (ht : ((bev.entry a).J.ctors s₁ c).recursiveTarget f = .inr a₁) :
    (cert (sibEntry … gp a s₁) c').recTargetIdx f' = famAux (a₁.cast (template_reg_length …).symm)
```

*Proofs.* `template_is_installing_run`: both are `ReplaceQueueAt` runs from the empty registry on the container's peeled constructor types (the template by [layout.md](layout.md) §2, the installing run by its own `BlockLayoutPos`, `Layout.lean:374-379`), with catalogues that agree on every former either run meets (the last conjunct of `ContainerCatalogueT`); `ReplaceQueueAt` is deterministic given its lookups. `template_reg_length`: from it and `blockSig` (`nnested := syn.registry.length`). `famAux_state`: the family map's key equations (`Layout.lean:309-317`) say the entry's key is the template key with levels copied and parameters instantiated; D4 says the container's auxiliary sort is the reading of the template key; then `univCopy_denotes` (`ReadsTheory.lean:890`), `reads_copyLevels` (`:1301`), `reads_instTerms` (`:1734`) and uniqueness of readings. `cert_rec_key_aux`: the same key equations and distinct keys.

```lean
/-- A matched mention is a slot of the container, with the slot's telescope and indices. -/
theorem backed_of_matched (a : Fin r) (a₁ : Fin (bev.entry a).J.nnested) (c₁) …
    (k := famAux (a₁.cast _)) (fd) (his : (cert k c_k).isChild fd = true) (a' : Fin r)
    (htgt : ((cert k c_k).ordChild fd his).target = .inr a')
    (hm : matchedHead (tDom at the written position of fd) (bDom at it) = some (.priv a'.val)) :
    NestedOrdEdgeBacked S (S a) (famIdx a) a₁ c₁ (famAux_state … a₁) ((cert k c_k).ordChild fd his) a' htgt
theorem recBacked_of_matched … (f) (hm : matchedHead … = some (.priv ((cert k c_k).recTargetIdx f).val)) :
    NestedRecEdgeBacked S (S a) (famIdx a) a₁ c₁ (f cast) ((cert k c_k).recTargetIdx f)

theorem zero_rank_nested (hnest : ∃ a : Fin r, 0 < (bev.entry a).J.nnested)
    (hzero : ∃ φ, syn.resultLevel.eval φ = 0) :
    ∃ famIdx rank hstate, (∀ k₀, famIdx k₀ (.inl (S k₀).sort) = k₀) ∧ ∀ k₀, RankAt S hvalid famIdx rank hstate k₀
```

`matchedHead` is the expression of `Layout.lean:329-339`. The two `backed` statements carry an ellipsis for the template's data and the casts; their content is fixed by the definitions they conclude.

*Proof of `zero_rank_nested`.* `famIdx a (.inl s₁) := sibEntry … gp a s₁`, `famIdx a (.inr a₁) := famAux (a₁.cast _)` of `a`'s group, `rank := groupRank gp pos`. Laws: section 3, `famAux_state`, `cert_rec_key_aux`. Take an edge of a family member `k` to `a'`, an ordinary child or a native recursive field, at written position `g`. By `cert_child_exit` or `cert_rec_exit` and `exit_mentions_priv`, the block's domain `bDom` at `g` mentions `.priv a'`. The matched head of `(tDom, bDom)` is `none` or the syntactic peeled head of `bDom`. If that head is a private family, the walk can only peel and stop there, so it is the exit and equals `.priv a'`. So either the matched head is `some (.priv a')`, or it is `none`, and in the second case `MentionsOutsidePeeledHead none (.priv a') bDom` holds and the last clause of `ZeroCheckNestedOK` gives `pos (gp.groupOf a') < pos g`.
- *Primary member.* The matched head is `none`: otherwise `tDom`'s peeled head is a sibling or a template auxiliary, a neutral head, so the container's own walk exits recursively at that field (the template is the installing run), against the field being ordinary in the container (D5).
- *Auxiliary member, matched.* `tDom`'s peeled head is a sibling `s'` or a template auxiliary `τ'`, and the family condition in `matchedHead` makes `a'` the family image, `famIdx a (.inl s')` or `famIdx a (.inr τ')`. The container's auxiliary constructor exits recursively there, so by D4 it has a slot at that position with that target. The slot's telescope and indices are the container's exit data under `extMap`; the edge's are the entry's exit data; the entry's domain is the instance of the template's at the group's levels and parameters with hits replaced, so the two agree by the reading lemma of [partial-replacement.md](partial-replacement.md), which gives the `TeleEqNoRec` and `IdxEqNoRec` of the backed predicate. ∎

## 6. The other two fields

```lean
theorem zero_idxTyping (a : Fin r) (c) (fd) (his : (cert a c).isChild fd = true) (a' : Fin r)
    (htgt : ((cert a c).ordChild fd his).target = .inr a') :
    let pf := (cert a c).ordChild fd his
    NestedTarget.IdxEqNoRec S (by omega)
      ((S a).ctorOrdCtx c fd.val (Nat.le_of_lt fd.isLt) ++ pf.tele.map (Sigs.Prefix.step (sig := .inductive ι) .refl))
      (.inr a')
      (fun i => (pf.indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))).map (.step .refl))
      (fun i => (pf.indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))).map (.step .refl))

theorem zero_ihChild (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) (f : Fin (ι.auxCtors a c).nIhs) :
    NestedIhChild S id hvalid haux a c f
```

`zero_idxTyping`: `pf.conv` types its right-hand side `Ctx.pi (NestedTarget.sortExpr S fd.val pf.arity (.inr a') pf.indices) (pf.tele.map step)` in `ctorOrdCtx`; inverting the typing of the `Π` telescope and of the `.ind` node gives each index at its index type. `zero_ihChild`: with `auxIdx := id` the certificate read by `NestedIhChild` is the entry's own. A slot `f` of `blockOf` at `(a, c)` is the recursive exit of the written field `(ev a c).recFields[f]` (`Block.lean:403-408`), and `ihFieldPos f` is its positional index. If that index is ordinary, the field is a child by the definition of `isChild`, the certificate's `tele` and `indices` are the collapse of the same exit's `Δ` and `κ` of which `ihTele f` and `ihIndices f` are the `extMap` image (`Block.lean:697-709`), and the two agree because the exit data is clean (the collapse and `extMap` of a clean term agree up to the renaming to positional order, `aux_field_exchange_noRec`, `ReplaceTheory.lean:3635`). If it is recursive, `cert_rec_exit` identifies the target, which is the equation `NestedIhChild` asks, and the telescope and indices agree with the container's recursive field by the `recTeleNoHere` and `recIdxNoHere` conversions of the certificate.

## 7. Assembly

```lean
theorem zero_capable_iff :
    (∃ ls : Fin ι.nlevels → Level 0, I.level{ls}.eval ![] = 0) ↔ ∃ φ, syn.resultLevel.eval φ = 0

theorem block_zeroGraph (hzero : ∃ ls : Fin ι.nlevels → Level 0, I.level{ls}.eval ![] = 0) :
    NestedZeroGraph S id hvalid haux

theorem block_nestedSupported₀ (hne : syn.registry ≠ []) : I.NestedSupported₀ P.E

theorem block_supported : Entry.SetSupported P.E (.inductive I)
```

`zero_capable_iff`: `ULevel.Denotes syn.universes syn.resultLevel bev.fe.level` (second conjunct of `RootReadsT`, `Evidence.lean:428`) and `I.level = bev.fe.level`. `block_zeroGraph`: `zero_idxTyping`, `zero_ihChild`, and `zero_rank_ordinary` or `zero_rank_nested` by cases on `∃ a, 0 < (bev.entry a).J.nnested`. `block_nestedSupported₀`: the three primary fields ([primary-states.md](primary-states.md) §1), the uniform parameters ([metalean-uniform.md](metalean-uniform.md)), and the graph `⟨r, S, id, hvalid, haux, block_zeroGraph⟩`. `block_supported`: `flat_setSupported` (`FlatSupport.lean:238`) when the registry is empty, and otherwise the right disjunct of `Entry.SetSupported` (`metalean/Metalean/SetSemantics/Consistency/Extension.lean:68`) from `block_nestedSupported₀`.
