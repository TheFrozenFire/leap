# Module theorem, theory side: origins, world morphisms and transported steps

**Unsigned draft by the Fable reviewer.**

This is the pure half of the module and artifact milestone. It is Lean over Metalean's rules and over the pure objects of the [session interface](session-interface.md) and the [module interface](module-interface.md); it mentions no Rust state, no bytes and no extracted code. It proves that a coupled diagram of worlds can be extended at a record whose step was justified at another cut: at a larger cut of the same input, at a second build of the same content, and at a receiver that replays a section. The [session theory](session-theory.md) and the [inductive theory](inductive-theory.md) justify a step at the cut where the checker ran; this plan moves it.

## Scope

Lean sources are relative to `kernel/verification/refinement` at `835d327e5a`. SE is `layered/Layered/Check/SigsEmb.lean`, SS is `layered/Layered/Check/SigsEmbSyntax.lean`, FR is `layered/Layered/Check/FootprintRestrict.lean`, MA is `layered/Layered/Check/M4Artifacts.lean`, SP is `layered/Layered/Nbe/Sound/SpinesAndCheckRules.lean`, E is `src/LeapRefinement/EndStatement`. T1 to T23 are the lemmas of the session theory and L8 is the coherence lemma of the inductive theory, section 10. `Cells`, `RecordView`, `PlacedRow`, `Placement`, `TWorld`, `TDiagram`, `CutWF`, `CatOK`, `CutSem`, `LedgerT`, `BindingsExtendT`, `StepT`, `CutOKT`, `RecordEvidence` and `session_arms` are those of the session interface and theory. `ModuleCut`, `ModuleItem`, `ReplayBlock`, `ReplayRow`, `Origins`, `QuotCapture`, `QuotGroups`, the captures `cap r site` and `capAt h r site`, the lookups `resolveAt` and `supportAt` with `resolveAt_graph`, `supportAt_graph` and `capture_keep`, `StepM`, `HomeEvidence`, `HomeBlock`, `CheckedBlockC`, `CatOKM`, `CutSemM`, `Placed`, `PlacedDelta` and `ReplayEq` are those of the module interface (its sections from "Cuts and replayed rows" to "Evidence plans, external sources and replay"). The handle type is `Nat` throughout, as the module interface instantiates it, and `index` is the identity; `Cut` below abbreviates `ModuleCut Nat` and an item is a `ModuleItem Nat`.

Three facts shape the plan.

1. A judgment of Metalean cannot be restricted to a sub-environment after the fact: a derivation's intermediate terms may mention heads that its endpoints do not, and Metalean has no normalization theorem to remove them. So a step is justified once, at the smallest cut that holds everything it used (its *home*), and every other world that contains the record receives the head-renamed entry. Nothing in this plan strengthens a judgment.
2. A reading is unique up to conversion only (a projection node chooses its hidden parameters), so two independent justifications of the same content produce convertible entries, not equal ones, and Metalean has no theory of environment maps up to conversion. Replay needs exact lookup naturality on the dependency slice. So each record has one *origin*, every other occurrence of that content takes the origin's entry, and independent checks of content the selection identifies are not both used for entries.
3. The maps between worlds are therefore determined by origins, and are unique. Functoriality, agreement of overlapping imports and the map out of a dependency slice built from several imports all follow from one uniqueness lemma (C0) and need no separate gluing argument.

The refinement supplies, for a fixed prefix, selection, plans and roots: the origin of every row, the correspondence of cells between a record and its origin, and the checker's evidence at each home. Section 8 lists these inputs exactly.

## 1. Lemmas used as they stand

| Lemma | Source | Use |
| --- | --- | --- |
| `EnvMap`, `EnvMap.id`, `comp`, `ofPrefix`, `snoc` | SE:349–385 | maps of environments along a head renaming that need not preserve order |
| `entryMapHead_id`, `entryMapHead_comp`, `entry_map_eq_mapHead` | SE:308–315 | composing renamings on entries |
| `MapsToHeadRen`, `all_right`, `noRec_liftSelf` | SE:410–426 | rule sets along a renaming |
| `SigsEmb`, `EnvSub`, `EnvSub.toEnvMap` | SE:428–533 | order-preserving case |
| `defeqR_mapHead`, `typeEqR_mapHead`, `teleWFR_mapHead`, `ctxWFR_mapHead` | SE:1404–1699 | judgments |
| `inductiveBlockWF_mapHead` | SE:1703 | block well-formedness |
| `env_all*_mapHead`, `publicRecrTele_mapHead`, `primaryMotiveBinders_mapHead`, `auxMotiveBinders_mapHead`, `public*CaseBinders_mapHead` | SE:884–1244, SS:683–717 | canonical telescopes of a block |
| `roleCoordMapHead`, `roleCoordMapHead_inj`, `indBlockDecorMapHead`, `localTeleMapHead` | SS:31–143 | coordinates, decorations, local telescopes |
| `genericProjOK_mapHead`, `telescopeProjOK_mapHead`, `canonicalProjTerm_mapHead`, `denoteCoord_mapHead`, `litC_mapHead`, `litN_mapHead`, `litS_mapHead` | SS:381–886 | projections, constants, literals |
| `NodePlaced`, `exprDenotes_mapHead_placed` | SS:899–987 | readings across two arenas |
| `rowReadsAsC_mapHead` and the rule lemmas before it | FR:47–380 | the model for N4 |
| `PropProjMotiveOKMapStable`, composition with a prefix | FR:415–455 | projection motives |
| `HeadRen.Injective`, `liftSelf`, `ofPrefix`; `DeltaEntries.transport`; `replay_delta_envMap_sound` | MA:8699–8900 | extension by a renamed entry |
| `exprDenotes_unique_defeq_gen` | SP:241 | the universal conjunct of `TypedRead` at `.all` |

`replay_delta_envMap_sound` is stated in a refinement file but mentions only Metalean and SE objects; the worker moves it, with `DeltaEntries`, `DeltaWF` and `HeadRen.Injective`, to a file without extracted imports.

## 2. Definitions

### 2.1 Cuts, items and tables

A cut is a `ModuleCut`, an item a `ModuleItem`: a submitted record or a `ReplayBlock`. The session's projections extend to a replayed block row by row: a `ReplayRow r` contributes the row `(r.key, r.installed)` at placement `r.atReceiver` in cells `r.cells`, safe when both flags of `r.installed` are clear. `rows`, `named`, `safeOccs`, `safeAxioms`, `placed` and `CutWF` of a cut are the session's with these rows at a `replay` item; a replayed block has no `RecordShape` beyond the distinctness of its placements and lookup keys. Which of its rows hold logical roles is not read off its group tag; it is read off its origin (2.2). `Sub s t` is the least relation with `Sub (.fresh e) (.fresh e)`, `Sub s t → Sub s (t.push x)` and `Sub s t → Sub (s.push x) (t.push x)`.

A table is taken at a capture. For a cut `h`, a row `r` and a read site, `capAt h r site` is the row's capture restricted to `h`; `W.pubAt c` is the session's `TWorld.pub` with `resolve := resolveAt c` and `support := supportAt c`, and `W.chkAt c` filters both by `W.coord` as `TWorld.chk` does. `W.logical` takes a capture in place of a cut and cells, and `CutSemM.rows` reads each row at `capAt h r site` for its installed-field sites. Of the session's T1 to T6, T1 is replaced by `resolveAt_graph` and `supportAt_graph`, T2 by `capture_keep`, and T3 to T6 mention a table only through its four fields and are unchanged. `CatOKM` is `CatOK` at a `ModuleCut`.

### 2.2 Origins

`Origins` and `home₁` are the module interface's. For a row of an item `x` at placement `o`, `O.org o` is the placement of a row of `O.homeItem (O.orgRec x)`, distinct rows of `x` stand for distinct rows, a row has a coordinate in a world of the diagram exactly when the row it stands for has one at home, and two rows of cuts of the diagram that stand for rows of one home item belong to items with the same `orgRec`. An item is *at home* in a cut when it is `homeItem` of its own origin and the cut's predecessor of it is `home₀`. For a cut `u`, `OrgInj u` says `O.org` is injective on the placements of the rows of `u`. An *origin embedding* of `u` into `t` is the function `φ` on placements of rows of `u` with `O.org (φ o) = O.org o` and `φ o` a row of `t`; it exists when every origin of `u` occurs in `t`, and under `OrgInj t` it is unique.

The diagram of this plan contains three kinds of cut: cuts of the inputs of the prefix, sub-cuts of them (a home is in general a sub-cut), and the slice cuts of selected external leaves, presented over the same view type. A leaf's cuts enter with their invariant as a hypothesis; every other cut is added by one of the two steps of section 7.

### 2.3 Placed rows

`Reloc` is four maps `decl name node level : Nat → Nat` between two cells; the module interface obtains them on the compared domains by composing the source-slot lookup, the qualified address lookup and the installed receiver handle, and they are arbitrary elsewhere. `decl` moves a key where it refers to a declaration (the constant of a `const` node, the owner of a `proj` node, the declaration operands of a kind); it follows the qualified declaration address. `name` moves a key where it is a structural name (a universe parameter, a binder name); it follows the interning of names. The two differ: a copied declaration moves while a universe parameter of the same spelling does not. For cells `a b`, a relocation `ρc` and a root `e`, `TreePlaced a b ρc e` is `NodePlaced` (SS:899–918) with `φ := ρc.decl`, `nodeMap := ρc.node`, `levelMap := ρc.level`, restricted to the node cells reachable from `e` in `a`, together with: every level cell reachable from those nodes is mapped constructor for constructor, a parameter cell `param p` going to `param (ρc.name p)`. For rows `r` in cells `a` and `r'` in cells `b`, `RowPlaced ρc r r'` says: the universe parameter lists correspond (`r'.params = r.params.map ρc.name`), the kinds are the same constructor with handles mapped (a definition's value by `node`, a constructor's parent and an inductive's constructor and sibling lists by `decl`, a recursor's rules by `decl` on the constructor and `node` on the right-hand side, numbers and flags equal), the type roots correspond by `node`, the two safety flags are equal, and `TreePlaced a b ρc` holds at the type root and at every value and rule root. `ItemPlaced x y` gives a bijection between the rows of `x` and of `y` that agrees with `O.org`, and for each pair such a relocation; for two records it also gives `DeclPlaced`, the same correspondence between the two submitted declarations in their `before` cells, for those components of the submission that the format retains (everything except the value of a theorem and of an opaque whose retained identity is not its body).

For an origin embedding `φ` and placed rows `r`, `r'` with relocation `ρc`, `RefsPlaced φ ρc r r'` says: for every name handle `n` occurring in a cell reachable from a root of `r`, in its kind, or (for a record) in the retained part of its submission, with `resolveAt (capAt s r site) n = some o` at a read site of `r` in its cut `s`, we have `resolveAt (capAt t r' site) (ρc.decl n) = some (φ o)` at the same site of `r'` in its cut `t`; and for every fixed spelling `k` whose binding a reading of `r` demands (the support of a natural or string literal occurring in its trees; `Eq`, `Quot` and `Quot.mk` at a quotient row) with `supportAt (capAt s r site) k = some o`, `supportAt (capAt t r' site) k = some (φ o)`. No other spelling is compared: the set of bound spellings and their routes differ between views.

### 2.4 World morphisms

```lean
structure WMor (Ws Wt : TWorld) (φ : Placement → Placement) where
  ρ : HeadRen Ws.ζ Wt.ζ
  env : EnvMap Ws.E Wt.E ρ
  inj : ρ.Injective
  seed : ρ.apply ((Head.here : Head punitSigs (.inductive PUnit.sig)).map Ws.pre.sigs) =
    (Head.here : Head punitSigs (.inductive PUnit.sig)).map Wt.pre.sigs
  coord : ∀ o rc, Ws.coord o = some rc → Wt.coord (φ o) = some (roleCoordMapHead ρ rc)
  decor : ∀ {ι} (η : Head Ws.ζ (.inductive ι)),
    Wt.indDecor (ρ.apply η) = (Ws.indDecor η).map (indBlockDecorMapHead ρ)
```

The decoration clause is an equation of options, so it reflects: a decorated image head has a decorated source. Every world of this plan has seed `punitEnv` (inputs are fresh allocations); the image milestone generalizes `seed`.

`Ext m exts addeds Wt₁`, for `m : WMor Ws₀ Wt₀ φ`, a source step `exts : Ws₀.E.as ⟶ Ws₁.E.as` with `BindingsExtendT Ws₀ Ws₁ exts addeds`, and a target world `Wt₁`, says there are `extt : Wt₀.E.as ⟶ Wt₁.E.as` and `m₁ : WMor Ws₁ Wt₁ φ` with

- the square `m₁.ρ.apply (η.map exts.sigs) = (m.ρ.apply η).map extt.sigs` for every head `η` of `Ws₀.ζ`;
- `BindingsExtendT Wt₀ Wt₁ extt (addeds.map fun p => (φ p.1, roleCoordMapHead m₁.ρ p.2))`;
- every head of `Wt₁.ζ` is `η₀.map extt.sigs` or `m₁.ρ.apply ηs` for a head `ηs` of `Ws₁.ζ` that is not in the image of `exts`;
- decorations reflect along `extt`: `Wt₁.indDecor (η.map extt.sigs) = some d₁ → ∃ d₀, Wt₀.indDecor η = some d₀ ∧ d₁ = d₀.map extt`.

Here `φ` is taken already extended to the placements of `addeds`.

### 2.5 The invariant

`CutSemM h W` is the session's `CutSem` with its three name-based quotient clauses (`quotName`, `quotOne`, `quotEq`) replaced by `QuotGroups W` over the `QuotCapture`s of the quotient rows of `h`, and with `rows` and `reserved` read at captures. `StepM` is the module interface's step relation: the session's `StepT` with each reading at `W.pubAt (capAt h r site)` and the quotient arms at the occurrences of the record's `QuotCapture`; at a block it is taken in the certified form `StepBlockC` of section 5. `TDiagramM` is the session's `TDiagram` over `ModuleCut Nat`. `RealizesM` is the session `RealizesT` with `StepM` at a submitted item and one more clause: at `h.push b` for a replayed block `b` it is `RealizesM D h ∧ ReplayStepT D h b` (section 6). `CutOKM` is `CutOKT` with `RealizesM`. For a diagram `D` and origins `O`:

```lean
structure Inv (fullInd : Bool) (D : TDiagramM) (O : Origins Nat) : Prop where
  ok : ∀ h hh, CutOKM fullInd D h hh ∧ CutSemM h (D.world h hh)
  orgInj : ∀ h, D.inDom h → OrgInj O h
  former : ∀ h hh {ι} (η : Head (D.world h hh).ζ (.inductive ι)), 0 < ι.nsorts
  reflect : ∀ h x (hh : D.inDom (h.push x)), decorations reflect from `D.world (h.push x)` to `D.world h`
  /-- Every item of every cut takes its origin's step. -/
  home : ∀ u x (hu : D.inDom (u.push x)), let κ := O.orgRec x
    ∃ (h₀ : D.inDom (O.home₀ κ)) (h₁ : D.inDom (O.home₁ κ)) (φ : Placement → Placement)
      (m : WMor (D.world _ h₀) (D.world u (D.closed _ hu)) φ) exts addeds,
      φ is the origin embedding of `home₁ κ` into `u.push x` ∧
      BindingsExtendT (D.world _ h₀) (D.world _ h₁) exts addeds ∧
      Ext m exts addeds (D.world _ hu)
```

`former` holds at the seed block by `PUnit.sig`; at a settled block it needs the block to have a former (section 8, item 5). `reflect` is a consequence of `ok` and is listed for use: by `CatOK.roles` at both cuts an old inductive head other than the seed's is decorated in the predecessor, the last conjunct of the step's `BindingsExtendT` gives its image the mapped decoration, and the seed's head is undecorated in both.

## 3. New lemmas about readings

**N1 (`reads_placed`).** The statement of `exprDenotes_mapHead_placed` (SS:929) with three changes: the table hypothesis `BindingTableMapAt` is asked, with `φ := ρc.decl`, only at declaration handles occurring in cells reachable from `e` and at the spellings whose literals occur there; `NodePlaced` is replaced by `TreePlaced … e`; and the universe parameter list of the target is `ps.map ρc.name` with its own `Nodup` proof, the two expressions being related by the cast along `List.length_map`. *Proof.* The induction of SS:940–987. Every case uses the node clause at the node it is at and recurses into children, which are reachable; the table is consulted at `const` and `proj` nodes (the second clause, at a handle of the tree) and at literals (the fourth clause). The `sort` and `const` cases need `UnivDenotes` at the mapped level: induction on the level tree, a parameter `p` at position `i` of `ps` going to `ρc.name p` at position `i` of `ps.map ρc.name` (`List.idxOf` of an injective image; injectivity on `ps` follows from the target's `Nodup`).

**N2 (`typedRead_placed`).** Let `EnvMap E₁ E₂ ρ`, `EnvWF E₂`, the hypotheses of N1 at `K₁ = K₂ = .all`, and `TypedRead E₁ .all B₁ a.node a.level ps hnd Ξ (fun _ => none) e r T`. Then `TypedRead E₂ .all B₂ b.node b.level (ps.map ρc.name) hnd' (localTeleMapHead ρ Ξ) (fun _ => none) (ρc.node e) (r.mapHead ρ) (T.mapHead ρ)`, up to the cast of N1. *Proof.* The reading is N1. The typing is `defeqR_mapHead` with `localTeleMapHead_toCtx` and `localTeleMapHead_letSubst` (used at SS:964–966). The universal conjunct is `exprDenotes_unique_defeq_gen` (SP:241) in `E₂` with `Γ := (localTeleMapHead ρ Ξ).toCtx`, both telescopes equal, both substitutions the let substitution, `hty` the mapped typing; its context is well formed because the mapped typing has a well-formed context.

**N3 (`typedRead_placed_stage`).** The same at `K₁ = K₂` one of `stageFRules`, `stageCRules`, `stageR0Rules` over `E₁.snoc (.inductive I)` and `E₂.snoc (.inductive (inductiveMapHead ρ I))` with the renaming `ρ.liftSelf`, given `EnvWF E₂`, `InductiveBlockWF E₂ (inductiveMapHead ρ I)` and, for each projection of the chosen reading, its generic selector certificate in the source predecessor `E₁` at its chosen levels and field (the hypothesis of the inductive interface's stage coherence). The mapped reading then has the mapped certificates in `E₂`, by `genericProjOK_mapHead` (SS:432). *Proof.* Reading and typing as in N2, with `MapsToHeadRen K (ρ.liftSelf _) K` for the three stage sets: each allows every rule at `.there η` and a fixed set of rule kinds at `.here` (E/Realizes.lean:420–436), and `liftSelf` fixes `.here` (the proof of `noRec_liftSelf`, SE:418). The universal conjunct is L8 of the inductive theory in the target stage world. L8 uses of the block only `EnvWF` of the predecessor, well-formedness of the successor and `InductiveBlockWF` of the block (its slot contexts are built in L0 from the family type formation, `CtorWF` and `InductiveWF.allRecrTele`, all fields or consequences of `InductiveBlockWF`), and for each projection of the chosen reading its predecessor certificate, which is the mapped one. A certificate cannot be recovered in the target from the stage reading alone: that would reflect a judgment from the successor to the predecessor.

**N4 (`rowReads_placed`).** Let `L₁ L₂ : LogicalWorld Nat` with `EnvMap L₁.E L₂.E ρ`, tables related as in N1 at the roots of `r`, `RowPlaced ρc r r'`, `L₂`'s cells and parameter list those of `r'`, coordinates related at `r.occ ↦ o'` (`L₁.B.coord r.occ = some rc → L₂.B.coord o' = some (roleCoordMapHead ρ rc)`), and decorations related by the equation of `WMor.decor`. Then `RowReads L₁ r r.occ → RowReads L₂ r' o'`. *Proof.* The proof of `rowReadsAsC_mapHead` (FR:231–380) with `exprDenotes_mapHead` replaced by N1, `hnd`/`hlev` replaced by `TreePlaced`, and each handle inside the row's kind replaced by its `ρc` image, which `RowPlaced` provides. The two clauses the session interface adds to `RowReadsAsC` are transported as T10's last paragraph transports them along a prefix, with `Expr.map` replaced by `Expr.mapHead`: `RowFieldExchange` by `ctxWFR_mapHead`, N5 on both substitutions, `typeEqR_mapHead` on the field conversions and `defeqR_mapHead` on the index judgments, the inverse equations and the IH order being equations of finite indices; the written constructor reading by N1 and induction on the literal Π prefix, its terminal conversion by `typeEqR_mapHead`, and the equivalence of raw use and public-field mention because `TreePlaced` preserves the shape of the stored type and `expr_mentions_mapHead` (used at FR:57) preserves mentions.

**N5.** (a) `SubstWFR E₁ K₁ Γ Δ σ → SubstWFR E₂ K₂ (Γ.mapHead ρ) (Δ.mapHead ρ) (fun v => (σ v).mapHead ρ)` under `EnvMap` and `MapsToHeadRen`: pointwise `defeqR_mapHead` and `Expr.mapHead_subst`. (b) `roleCoordMapHead` and `indBlockDecorMapHead` commute with composition of renamings and with `RoleCoord.map`/`IndBlockDecor.map` along a prefix: cases on the coordinate; fieldwise on the decoration with `Ctx.mapHead` functoriality. (c) (`EnvMap.snoc_left`) If `EnvMap E₁ E₂ ρ`, `e : Entry ζ₁ sig`, `η₂ : Head ζ₂ sig` and `E₂.get η₂ = entryMapHead ρ e`, then the renaming `ρ⁺` of `ζ₁.snoc sig` with `ρ⁺ (.there η) = ρ η` and `ρ⁺ .here = η₂` satisfies `EnvMap (E₁.snoc e) E₂ ρ⁺`. Cases on the head: at `.there η`, `(E₁.snoc e).get (.there η)` is `(E₁.get η).map (.step .refl)`, which is `entryMapHead (.step .refl).toHeadRen (E₁.get η)` by `entry_map_eq_mapHead`, and `ρ⁺ ∘ (.step .refl).toHeadRen = ρ`, so `entryMapHead_comp` and the hypothesis give the equation; at `.here` the same computation with `e`. (d) `WMor.comp`: componentwise from `EnvMap.comp`, composition of injective maps, and (b). (e) A prefix `ext` with `BindingsExtendT W₀ W₁ ext added` and decorations reflecting gives `WMor W₀ W₁ id` with `ρ := ext.sigs.toHeadRen`: `EnvMap.ofPrefix`, `HeadRen.Injective.ofPrefix`, the first three conjuncts of `BindingsExtendT` for the seed, its fourth for coordinates, its last and the reflection for decorations. (f) A prefix between two signature lists is unique as a map of heads: induction on the two prefixes, a `step` and a `refl` between the same lists being impossible by length. So the step between two worlds of the diagram has one head map, and `BindingsExtendT` and `Ext` depend on the list `addeds` only through membership, the members being determined by the two coordinate maps (fifth and sixth conjuncts).

## 4. Uniqueness and coherence

**C0 (`wmor_unique`).** Let `m m' : WMor Ws Wt φ`, `CatOKM s Ws` for some cut `s`, and `0 < ι.nsorts` for every inductive head of `Ws.ζ` other than the seed's. Then `m.ρ.apply η = m'.ρ.apply η` for every head `η`. *Proof.* By `CatOK.roles`, `RolesBound Ws sig η`. A constant head has an occurrence `o` with `Ws.coord o = some (.const kind nl η)`; `coord` of both morphisms gives `Wt.coord (φ o) = some (.const kind nl (m.ρ.apply η))` and the same with `m'`, and the constructor is injective. A quotient head: the same with `.quotTy`. An inductive head at the seed position: the head at the seed position of a signature is unique, so `η` is the seed head and `seed` of both gives the equation. Any other inductive head: `0 < ι.nsorts` gives a former occurrence with coordinate `.ind η ⟨0, _⟩`, and the argument for constants applies.

**C1 (`coherence`).** Assume `Inv fullInd D O`. Let `u`, `t` be in the domain and let every origin of `u` occur in `t`, with `φ` the origin embedding. Then there is a `WMor (D.world u) (D.world t) φ`, and for cuts `u`, `t`, `v` these morphisms compose. *Proof.* Composition is C0 applied to the composite (N5d) and the morphism of the composite embedding, which is the origin embedding of `u` into `v`. Existence is by induction on `u`, whose predecessors are in the domain.

`u = .fresh e`: its world is the fresh world, with environment `punitEnv` and no coordinate or decoration. Take `ρ := (D.world t).pre.sigs.toHeadRen`: `EnvMap.ofPrefix`, `Injective.ofPrefix`, `seed` by definition, `coord` vacuous, and `decor` because the seed head of `D.world t` has no decoration (`CatOK.roles` at the seed position).

`u = u₀.push y`: every origin of `u₀` occurs in `t`, so the induction hypothesis gives `m₀ : WMor (D.world u₀) (D.world t) φ`. The rows of `y` have the origins of the rows of exactly one item `y'` of `t` (items are atomic and `OrgInj t`); let `t₀'` be the cut of `t` just before `y'` and `t₁' := t₀'.push y'`, both in the domain, and let `pfx : WMor (D.world t₁') (D.world t) id` be the composite of the prefix morphisms of N5e along the items of `t` after `y'` (`Inv.reflect` supplies the reflection). Let `κ := O.orgRec y = O.orgRec y'`. `Inv.home` at `(u₀, y)` gives `m_u : WMor (D.world (home₀ κ)) (D.world u₀) _`, the source step `exts`, `addeds` and `Ext m_u exts addeds (D.world u)`; at `(t₀', y')` it gives `m_t` and `Ext m_t exts' addeds' (D.world t₁')` for the same source worlds, and by N5f the two steps have the same head map and lists with the same members, so they may be taken equal.

If the home step adds no head (`exts` is an identity of signatures), `D.world u` has the signature of `D.world u₀` by the third clause of `Ext`; take `ρ := m₀.ρ`. `env`, `inj`, `seed` and `decor` are those of `m₀` up to the identity prefix. `coord` at an old placement is `m₀.coord` with the fourth conjunct of both `BindingsExtendT`. `coord` at a placement of `y`: the pair is `(φ_u o, roleCoordMapHead m_u.ρ rc)` for a pair `(o, rc)` of `addeds`, and the corresponding pair of `y'` is `(φ_t o, roleCoordMapHead m_t.ρ rc)` mapped along `pfx`. The two renamings `m₀.ρ ∘ m_u.ρ` and `pfx.ρ ∘ m_t.ρ` (with the step into `t₁'`) are world morphisms from `D.world (home₀ κ)` to `D.world t` over the origin embedding of `home₀ κ` into `t`, so they agree by C0, whose hypotheses are `Inv.ok` and `Inv.former` at `home₀ κ`. N5b turns this into the equation of coordinates.

If the home step adds a head of signature `sig` with entry `e`: `Ext` gives `(D.world u).ζ = (D.world u₀).ζ.snoc sig` with entry `entryMapHead m_u.ρ e` at the new head, and the new head of `D.world t₁'` has entry `entryMapHead m_t.ρ e`; let `η' ` be its image in `D.world t` along `pfx`. Define `ρ` by N5c with `ρ := m₀.ρ` on old heads and `.here ↦ η'`. Its hypothesis is `(D.world t).E.get η' = entryMapHead m₀.ρ (entryMapHead m_u.ρ e)`. The left side is `entryMapHead (pfx.ρ ∘ step ∘ m_t.ρ) e` by `pfx.env`, `Ext`'s morphism at the new head and `entryMapHead_comp`; the right side is `entryMapHead (m₀.ρ ∘ m_u.ρ) e`; the two renamings agree by C0 as above. `inj`: `m₀.ρ` is injective and `η'` is not in its image, because a head in its image is bound, by `coord`, at placements `φ o` with `o` a row of `u₀`, while `η'` is bound at the placements of `y'`, which are different rows of `t` by `OrgInj`, and coordinates are injective (`TWorld.coordInj`); a head with no bound placement is the seed head, which is in the image and is not `η'`. `seed` is `m₀.seed`. `coord` at old placements is `m₀.coord` and the fourth conjunct; at the placements of `y` it is the argument of the previous case with the new head sent to `η'`. `decor` at an old head is `m₀.decor` with `Inv.reflect` for `u`; at the new head both sides are the decoration of the home step's new head mapped by the two equal renamings (`WMor.decor` of the two `Ext` morphisms, and of `pfx`). ∎

C1 is what the refinement plan calls the theory's coherence lemma. Applied to a dependency slice of a section and a receiver it gives the environment map of replay with no gluing step: the slice's origins occur in the receiver, whichever imports brought them and in whatever order. Applied to a sub-cut and a larger cut of one input it is an `EnvSub`, because the origin embedding is then the identity on placements and both cuts list their items in the order of the input (induction on `Sub`, `keep` and `skip` following the two cases above).

## 5. Transporting a step

Throughout, `m : WMor Ws₀ Wt₀ φ`, `EnvWF Ws₀.E`, `EnvWF Ws₁.E`, `EnvWF Wt₀.E`.

**X0 (`ext_exists`).** Let `BindingsExtendT Ws₀ Ws₁ exts addeds` be a source step of one of three shapes: (a) `Ws₁.E` is `Ws₀.E.snoc e`, every pair of `addeds` is at the new head, and `Ws₁.indDecor` at the new head is given; (b) `Ws₁.E = Ws₀.E` and `addeds = [(o, rc)]` with `rc` a role of an old head that no placement of `Ws₀` holds; (c) `Ws₁ = Ws₀` and `addeds = []`. Let `φ` send the placements of `addeds` injectively to placements without coordinate in `Wt₀`. Then there is `Wt₁` with `Ext m exts addeds Wt₁` and `EnvWF Wt₁.E`. *Proof.* (a) `Wt₁` is `Wt₀.snoc (entryMapHead m.ρ e)` (T7) at the first pair, followed by `bindRole` (T9) for the remaining pairs, each at `(φ o, roleCoordMapHead (m.ρ.liftSelf sig) rc)`, with the decoration of the new head `indBlockDecorMapHead (m.ρ.liftSelf sig)` of the source's. `EnvWF` and `EnvMap` at `m.ρ.liftSelf sig`, its injectivity and the square are `replay_delta_envMap_sound` (MA:8863) at the one-entry delta, whose `DeltaWF` premise is `EntryWF Ws₀.E e` from `EnvWF Ws₁.E`. `BindingsExtendT` is T8 and T9's conclusion. `coord` of the new morphism at an old placement is `m.coord` and N5b; at an added one it holds by construction. `decor`: old heads by `m.decor` and T7's definition of the decoration on old heads, the new head by construction. The third and fourth clauses of `Ext` are a case split on a head of a `snoc` and T7's definition. (b) `Wt₁ := Wt₀.bindRole (φ o) (roleCoordMapHead m.ρ rc)`, under the further premise that no placement of `Wt₀` holds that role; the morphism is `m` with one more coordinate. The premise does not follow from the morphism: an item of the target with another origin could hold the role. Shape (b) occurs only at a quotient member, and there the premise is the quotient clauses of `CutSem` at the target with the distinctness of the target's names (a second holder would be a second row of the same primitive of the same group); it is discharged in X1's quotient item. (c) `Wt₁ := Wt₀`.

**X1 (`coupling_transported`).** In the situation of X0, let `s₁ = s₀.push x`, `t₁ = t₀.push y`, `CutWF t₁`, `CatOKM`, `CutSemM` and the ledger at `(s₀, Ws₀)`, `(s₁, Ws₁)` and `(t₀, Wt₀)`, `ItemPlaced x y`, `RefsPlaced φ` for each pair of rows, `CapturePlaced φ` for each quotient row, the placements of `addeds` being exactly those of the safe rows of `x` and `φ` following the bijection of `ItemPlaced`, and `Ext m exts addeds Wt₁`. Then `CatOKM t₁ Wt₁`, `CutSemM t₁ Wt₁` and the ledger at `t₁`, given the two items below. *Proof.* T13 with (a) the placement hypothesis, (b) the third clause of `Ext` (a new head is the image of a new source head, whose roles are bound by `CatOK` at `s₁` to placements of `x`, hence by `coord` to placements of `y`), (c) the fourth clause. T10 with hypothesis 0 from the placement hypothesis; 1 from `CutSem.rows` at `s₁` for the rows of `x` and N4 along the extended morphism, its table hypothesis being `RefsPlaced` composed with `coord` (a resolved handle of the tree goes to a placement whose coordinate is the mapped one, and the checker table's filter keeps it because the mapped coordinate is defined); 2 the fourth clause of `Ext`; 3 because `RowPlaced` preserves the kind; 5 by T11 when no row of `y` has one of the seven reserved names, and otherwise from `CutSem.reserved` at `s₁`, the support clause of `RefsPlaced` and `litC_mapHead`, `litN_mapHead` (SS:844–867), the block that carries a reserved name carrying all the names its clause mentions; 6 at old heads by T12's argument along `extt`, and at the new head by instantiating the source's `PropProjMotiveOKStable`, which quantifies over all well-formed targets of seed-preserving environment maps, at the composite of `m₁.ρ` with the target's own map (FR:448). The ledger is T14 with (a) for a new axiom row of `y`: the source ledger at `s₁` gives a reading of the origin row's type in `Ws₀` through the public table of `s₀`, N1 along `m` gives the reading of the placed row's type in `Wt₀`, and the entry's type is its `mapHead` by the first clause of `Ext` and `EnvMap`; (b) the third clause of `Ext` and the source ledger's backward direction.

The ledger's reading needs the target's public table at the predecessor to resolve every handle of the axiom's type; it does, because the handles resolve at the source predecessor and `RefsPlaced` moves them to older rows of `t₁` (`φ` maps `s₀` into `t₀`).

**Q (`quotGroups_transported`).** `CapturePlaced φ` says the `QuotCapture` of a quotient row of `y` is the `φ`-image, field by field, of the capture of the row of `x` it stands for. Then `QuotGroups` at `(t₀, Wt₀)` and at `(s₁, Ws₁)` give `QuotGroups` at `(t₁, Wt₁)`. *Proof.* `QuotGroups` consists of equations between coordinates of captured placements and the `eqHead` of a quotient head. For a capture of a row of `t₀`: each coordinate equation moves along `extt` by the fourth conjunct of the target's `BindingsExtendT`, and `eqHead` by `Env.get_map` and the `quot` case of `Entry.map` (the computation of T10′). For a capture of a row of `y`: the equations hold at `(s₁, Ws₁)` for the origin's capture, each coordinate moves to the placed occurrence by `m₁.coord` with `roleCoordMapHead` on the quotient roles, the `Eq` block equation by `EnvMap.get_block` and `eq_block_mapHead` (SE:397, 1806), and `eqHead` by `EnvMap.get_eqHead` (SE:402). This replaces T10's hypothesis 4.

Q says nothing about vacancy. A fresh quotient member needs `∀ p, Wt₀.coord p ≠ some (quotRole kind ηQ)` at the target predecessor (the precondition of T9, the premise of X0 case (b)), which is a statement about every retained placement and does not follow from the captures: a hidden older member of the same family is the counterexample of the module interface's last paragraph. X0 and the home arm of a quotient member take vacancy as a premise until the kernel's admission and replay condition, or the coordinate requirement, is ruled on.

**X2 (`step_transported`).** In the situation of X1 with `x`, `y` records, `StepM fullInd s₀ x Ws₀ Ws₁` and `DeclPlaced` for the two submissions, `StepM fullInd t₀ y Wt₀ Wt₁` holds, except for the body conjunct of a theorem or erased opaque, which is RC below. *Proof.* By the dispatch of `StepM`; witnesses are the `mapHead` images of the source's.

- `StepFlagged`: shape (c), the conclusion is `Ext`'s `BindingsExtendT` at the empty list.
- `StepConst`: `A := A_s.mapHead m.ρ`, `u` unchanged, `entry := entryMapHead m.ρ entry_s`. The type's `TypedRead` is N2; `Wt₀.E ⊢ A : .sort u` is `defeqR_mapHead`; the theorem's level condition is unchanged; for a definition the value's `TypedRead` is N2 and its typing `defeqR_mapHead`; the entry equations are `entryMapHead` on the three constructors; the last conjunct is `Ext`.
- `StepQuotType`: `ηEq := m.ρ.apply ηEq_s`, `occEq := φ occEq_s`, the target's captured `Eq` occurrence by `CapturePlaced`, with its coordinate by `coord`; the block equation by `EnvMap.get_block` (SE:397) and `eq_block_mapHead` (SE:1806); `TypedRead` by N2; `quotHeadSpec` commutes with `mapHead` (`headSpec_term_mapHead`, SS:564, and its type analogue); the two judgments over the extended environment by `defeqR_mapHead` along `m.ρ.liftSelf`, which is an `EnvMap` of the two extended environments by `EnvMap.snoc`.
- `StepQuotMember`: the same with `ηQ := m.ρ.apply ηQ_s`, shape (b).
- `StepBlock`: the home step is taken in its *certified* form `StepBlockC`, which is `StepBlock` with, at every `TypedRead` at a stage rule set, the predecessor selector certificates of the projections of its chosen reading. `StepBlockC` implies `StepBlock`, the block arm of the inductive theory proves it (it has the certificates when it applies stage coherence), `RealizesM` asks it at a local block step, and X2 transports it to itself by N3. `I := inductiveMapHead m.ρ I_s`, `decor := indBlockDecorMapHead (m.ρ.liftSelf _) decor_s`. `InductiveBlockWF` is `inductiveBlockWF_mapHead`. The table `B` of the target is the target's public table at the successor cut, and its decoration at the new head is `Ext`'s. The correspondences are transported clause by clause according to the kind of clause, as in the table.

| Kind of clause | Examples | Transport |
| --- | --- | --- |
| a judgment of Metalean at `.all` or a stage rule set | the conversions of former and constructor types to the block's telescopes; the context, substitution, field and index judgments of `TypedFieldExchange` | `defeqR_mapHead`, `typeEqR_mapHead`, `ctxWFR_mapHead`, N5a, with `MapsToHeadRen` of the stage sets from N3 |
| a typed reading of a submitted or installed tree | former types, constructor types, recursor types, rule right-hand sides | N2 at `.all`, N3 at a stage, the trees related by `DeclPlaced` or `RowPlaced` |
| a canonical term or telescope of the block | `argTele`, `ctorHeadSpec … .type`, `publicRecrTele`, the motive and case binders, the redex and right-hand side of a rule | the `env_all*_mapHead`, `publicRecrTele_mapHead`, `*Binders_mapHead`, `publicRule*_mapHead` (FR:110–211), `recrHeadSpecWithPerm_term_mapHead` (FR:123) lemmas |
| an equation or order of finite indices, counts, flags | `nsortsEq`, `nparamsEq`, arities, the IH order of `TypedFieldExchange`, `roleCountEq` | unchanged, with the counts of the placed submission equal by `DeclPlaced` |
| a statement about the stage table | `FamilyStageTable` | the target's stage table is the one its five equivalences define over the target's predecessor table; each equivalence transports because resolution of the tree's handles and of the family names is moved by `RefsPlaced` and the family placements by `φ` |
| a raw-tree computation | `DiscoverQueueRun`, `peelRawPis`, the seed queue of `AuxDiscoverySpec` | N6 below |
| a catalogue of the predecessor cut | `PriorContainerCatalogue` | rebuilt at `t₀` by the construction the inductive theory uses at `s₀`, which needs only `CatOK` and `CutSem` there; it agrees with the source's catalogue on the names occurring in the block's trees, by `RefsPlaced` |

**N6 (`discover_placed`).** `DiscoverQueueRun containers primaryNames params [] queue reg` depends on `containers` only at the names occurring in `queue`, and is preserved by a relocation of the raw trees that maps those names by `ν`, with the registry's container placements mapped by `φ` and its raw levels and abstracted parameters mapped by `ρc`. *Proof.* Induction on the run (E/Realizes.lean:815–912): each `DiscoverExprStep` inspects one node of a tree of the queue, consults `containers` at the head name of an application spine in that tree, and compares registry keys structurally; `TreePlaced` maps the node, `RefsPlaced` maps the lookup, and structural equality of keys is preserved because `ρc` is applied to both sides and placements are mapped injectively.

**The certified reading.** `ExprDenotesC E₀ I` is the inductive `ExprDenotes` (E/Syntax.lean:613–676) over `E₀.snoc (.inductive I)` with one more premise in its `proj` constructor: the owner is an older head `.there η₀`, and `GenericProjOK E₀ η₀ ηU₀ sSort c hi ls v fieldIdx` holds at the node's levels, certificate level and field, with `ηU₀` the seed head of `E₀`. Forgetting the premise gives `ExprDenotes`. `TypedReadC` is `TypedRead` with its first conjunct an `ExprDenotesC`; its universal conjunct still ranges over all plain readings. `StepBlockC` is `StepBlock` with every `TypedRead` at `stageFRules`, `stageCRules` or `stageR0Rules` inside `SubmittedIndCorresp` and `GeneratedRecCorresp` replaced by `TypedReadC`. N3 maps an `ExprDenotesC` to an `ExprDenotesC`: the added premise by `genericProjOK_mapHead`, the owner staying an older head because `liftSelf` sends `.there η₀` to `.there (ρ η₀)`.

**The correspondences field by field.** Primes denote the target's data: `I' := inductiveMapHead m.ρ I`, `decor'` the mapped decoration, `ρ⁺ := m.ρ.liftSelf (.inductive ι)`, `ps' := ps.map ρc.name`, and `ν` the bijection between the structural names of the handles of the source trees and of their relocated handles (it is not the identity when the target installs a copy).

`SubmittedIndCorresp` (E/Realizes.lean:1095–1129).

| Field | Transport |
| --- | --- |
| `nsortsEq`, `nparamsEq` | counts, equal by `DeclPlaced` |
| `levelsExist`: `ps`, `hnodup`, `hnl`, `B_F` | `ps'` with its `Nodup`; the stage table of the target |
| `FamilyStageTable` (:519–554) | the stage-table row of the table above; `famOcc` is the placement of the target record's former rows |
| `AuxDiscoverySpec` (:1024–1065): `primaryNames`, `psNames` | the target's names, `ν` of the source's |
| … `PriorContainerCatalogue` | rebuilt at `t₀` |
| … seed queue, `DiscoverQueueRun` | N6 |
| … per auxiliary: container coordinate, sort, raw levels | `m.coord` at the mapped container placement with `auxSortMapHead` (SE:226); equal numbers; `rawUnivToLevel` commutes with `ν` on parameter names |
| … per auxiliary: `RawExprReadsIn … eParam ∧ HEq eParam (aux.params q)` | N1 for raw trees: the induction of N1 on a decoded tree instead of cells, names moved by `ν`; `auxSortMapHead` for the equation |
| per former: parameter list, index count, constructor count | `DeclPlaced` |
| per former: `TypedRead … A (.sort u)` at `.all`, `A ≡ (I.argTele s).pi (.sort I.level)` | N2; `defeqR_mapHead` with `inductiveMapHead` on `argTele` and `level` (SE:276) |
| per constructor: parameter list, arity | `DeclPlaced` |
| per constructor: `TypedRead … C_ty (.sort uC)` at `stageFRules` through `B_F` | N3 |
| per constructor: `TypeEqR … C_ty (ctorHeadSpec … decor …).type` | `typeEqR_mapHead` along `ρ⁺`; the head specification commutes with `mapHead` (SS:564–682) |
| `fieldExchanges` | the `RowFieldExchange` paragraph of N4, at `stageFRules` |

`GeneratedRecCorresp` (E/Realizes.lean:1231–1337); `exactRoles` is not a field of the pure copy.

| Field | Transport |
| --- | --- |
| `roleCountEq`, `nsortsEq` | counts; the installed rows correspond by `ItemPlaced` |
| `recNameFor` and the two row lookups | `ρc.decl ∘ recNameFor`; the rows `ItemPlaced` pairs with the source's |
| the recursor row: safety, parameter list, kind, the four counts, rule count | `RowPlaced` |
| the K-flag equivalence | unchanged: it mentions `ι` and `I.level`, and `inductiveMapHead` keeps the level |
| owner name, primary (`NameHandleEq` of the submitted former name and the row's owner) | both handles resolve to the former's placement in the source's successor cut, hence by `RefsPlaced` to one placement in the target's, and a placement has one name |
| owner name, auxiliary (`resolve` and coordinate of the container) | `RefsPlaced`, `m₁.coord`, `auxSortMapHead` |
| `R_ty`: `TypedRead` at `stageCRules`, `TypeEqR` at `stageCRules` to the recursor head type, conversion at `.all` | N3; `typeEqR_mapHead`; `defeqR_mapHead`; the `.type` analogue of `recrHeadSpecWithPerm_term_mapHead` (FR:123), from `publicRecrTele_mapHead` (SS:717) |
| per rule: field count; constructor label | `RowPlaced`; as for the owner name |
| per rule: `ihSpecs`, its two length equations, `OrientedRuleRhs` | `ihSpecs` mapped by `ρc.node`; N7 |
| per rule: `rhsExpr` with `TypedRead` at `stageR0Rules` and at `.all` at `redexPi` | N3 and N2 with `publicRuleRedexPiType_mapHead` (FR:202) |
| per rule: `redexCtx ⊢ rhsExpr.wkClosed.apps allVars ≡ satRedex : redexRet` | `defeqR_mapHead` with `publicRuleRedexCtx_mapHead` (FR:110), `publicRuleRedexRet_mapHead` (FR:187), `publicRuleSaturatedRedex_mapHead` (FR:211), `expr_wkClosed_mapHead` |

`PositionalIndCorresp` (E/Realizes.lean:1340–1402).

| Field | Transport |
| --- | --- |
| `wf` | `inductiveBlockWF_mapHead` |
| `nsortsEq`, `nparamsEq`, `roleCountEq` | counts |
| `kIndDenotes` | N8, with the target's `kI` the renumbered one; the size equations are unchanged by renumbering |
| `recursorRulesTyped`: row, safety, parameter list, kind, counts | `RowPlaced` |
| … `TypedRead … recDecl.ty R_ty (.sort uR)` at `.all` | N2 |
| … per rule: field count; `TypedRead … rule.rhs rhsExpr redexPi` at `.all` | `RowPlaced`; N2 with the `mapHead` equation of `posRuleRedexPiType`, proved as FR:202 with the positional head specification |

**N7 (`orientedRuleRhs_placed`).** `OrientedRuleRhs decor post recNameFor psRec idx c ihSpecs rhs` (E/Realizes.lean:1150–1218) is preserved when the cells are relocated by `ρc` with `TreePlaced` at `rhs`, `recNameFor` composed with `ρc.decl`, `psRec` mapped by `ρc.name` and `ihSpecs` by `ρc.node`, and the decoration replaced by its `mapHead`. *Proof.* The predicate inspects the raw tree of the right-hand side (its binders, application spines, bound indices and the recursor names at IH positions), the permutation of the decoration and `publicIhCoreIdx`; `TreePlaced` maps each inspected cell, the permutation and `publicIhCoreIdx` are those of the source because `indBlockDecorMapHead` keeps `ctorPerm`, and name comparisons are between relocated handles on both sides.

**N8 (`kInductive_renumbered`).** For a head renaming `ρ`, let `ρ.pos` be the induced map on entry positions, and let `kI.renumber ρ.pos` replace every position in the K-syntax of `kI` (the `pos` and `punitPos` arguments of `KExpr`, `Metalean/Checker/Value/Syntax.lean:204–225`, and the head positions of `KHead`). If `EnvMap E₁ E₂ ρ` and `KInductive.Denotes E₁ η kI blk`, then `KInductive.Denotes E₂ (ρ.apply η) (kI.renumber ρ.pos) (inductiveMapHead ρ blk)` up to `EnvMap.get_block`. *Proof.* The proofs of `KExpr.Denotes.map` through `KInductive.Denotes.map` (`Metalean/Checker/Value/NoRec.lean:34–199`), which are the case of a prefix, where positions do not move: each constructor of the denotation relation looks up a head by position and relates arguments recursively; replace `Head.map pre.sigs` by `ρ.apply`, the position by `ρ.pos`, `Env.get_map` by the `EnvMap` equation, and `Expr.map` by `Expr.mapHead`. The `instSelf` rewriting at NoRec.lean:113–161 already goes through `mapHead` of a lifted renaming.

**RC (`const_retyped`).** Let `y` be a theorem or opaque record at `(t₀, Wt₀)` with the scoped `ConstEvidence` of `HomeEvidence t₀ y`, `CatOKM` and `CutSemM` at `(t₀, Wt₀)`, and let `A_c` satisfy `TypedRead Wt₀.E .all (Wt₀.pubAt (capAt t₀ y sigSite)) … sig.ty A_c (.sort u_c)` at the submitted signature's site. Then the body conjunct of `StepConst` holds with the type `A_c`: there is `v'` with `TypedRead … v v' A_c` and `Wt₀.E ⊢ v' : A_c`. *Proof.* The evidence at `Wt₀` gives `A`, `u`, a typed reading of the type at `A`, and `v'` with `TypedRead … v v' A`. The universal conjunct of the reading at `A_c`, applied to the reading `A`, gives `A_c ≡ A` at `.sort u_c`; conversion retypes `v'` and every reading of `v` at `A_c`, which is the three conjuncts of `TypedRead … v v' A_c`. ∎

So a record that takes its entry from an origin elsewhere keeps its own checker's evidence for exactly the part the format does not retain, and takes everything that enters the environment from the origin.

## 6. Replay

For a replayed block `b` after a receiver cut `t₀`, with origin record `κ`:

```lean
def ReplayStepT (D : TDiagramM) (O : Origins Nat) (t₀ : ModuleCut Nat) (b : ModuleItem Nat) : Prop :=
  ∃ (hh₀ : D.inDom t₀) (hh₁ : D.inDom (t₀.push b))
    (h₀ : D.inDom (O.home₀ (O.orgRec b))) (h₁ : D.inDom (O.home₁ (O.orgRec b)))
    (φ : Placement → Placement) (m : WMor (D.world _ h₀) (D.world _ hh₀) φ) exts addeds,
    BindingsExtendT (D.world _ h₀) (D.world _ h₁) exts addeds ∧
    Ext m exts addeds (D.world _ hh₁)
```

This is the pure content of the signed `ReplayEq` for one block: the receiver keeps its seed and extends `aboveSeed` by exactly the step `Ext` describes (the first three conjuncts of the target's `BindingsExtendT`); its new entry is the source's under the renaming induced by the placement; every new role is the transported source role at the placed occurrence; and no other head or coordinate appears. A flagged block is shape (c). The bridge to the signed predicate, with its bytes, addresses and selected nodes, is the refinement's.

**R (`replay_block`).** Let `Inv fullInd D O`, `t₀` in the domain, `b` a replayed block with `CutWF (t₀.push b)`, `¬ D.inDom (t₀.push b)`, `κ := O.orgRec b` with both home cuts in the domain, every origin of `home₀ κ` occurring in `t₀`, the origins of `b`'s rows not occurring in `t₀`, `ItemPlaced (homeItem κ) b` and `RefsPlaced`. Then there is `W₁` such that `Inv fullInd (D.extend (t₀.push b) W₁ _) O`. *Proof.* C1 gives `m`. The home step is the step of the diagram between its two home worlds, with `BindingsExtendT` from `RealizesM` there (each clause of `StepT` and of `ReplayStepT` ends in one). X0 gives `W₁` and `EnvWF`; the target placements have no coordinate by `CatOK.dom` at `t₀` and `CutWF`. X1 gives `CatOK`, `CutSem` and the ledger. `RealizesM` at the new cut is `ReplayStepT` by construction. `Inv.orgInj` is the freshness hypothesis; `former` because the new head has the signature of the source's; `reflect` is the fourth clause of `Ext`; `home` at the new item is the construction, and at older items it is unchanged because `D.extend` keeps old worlds (T23's argument).

**PD (`placedDelta_worlds`).** Let an import append the blocks `b₁ … b_k` in directory order to a receiver cut `t₀`, each added by R, and let `σ₀` be the dependency slice cut of the selected source and `σ_j` its extension by the first `j` source blocks, all in the diagram. Then the world fields of the interface's `PlacedDelta` hold between `D.world t₀` and `D.world (t₀.push b₁ … b_k)`: the dependency head renaming with `EnvMap`, injectivity, seed, roles and decoration is C1's morphism from `σ₀` to `t₀`; the worlds and extensions in block order are the `Ext`s of R, whose morphisms are C1's from `σ_j` to the `j`-th receiver cut by C0; the optional role at a placed address is the transported one by `WMor.coord`; preservation and reflection of the constructor, recursor, quotient and nested operations at a placed head are `EnvMap` with the last conjunct of `replay_delta_envMap_sound` (`RecAllowed` in both directions) and `MapsToHeadRen.all_right`; the ledger in both directions over the delta with the predecessor's preserved is X1's ledger at each block; and `AboveSeedExtendsByPlacedDelta` and `SameSeed` are the first three conjuncts of the `BindingsExtendT`s composed, the identity for an empty delta. The comparisons of relocated source rows with installed rows are the refinement's `ItemPlaced` and are not proved here. For a writer node the cuts `σ_j` are the writer's slice and its prefixes; for a leaf they are the leaf's slice cuts.

## 7. The theorem the refinement composes with

```lean
theorem module_arms (fullInd : Bool) (O : Origins Nat) :
    -- an item at home: the session arm at its home cut
    (∀ D h q (hh : D.inDom h), Inv fullInd D O → CutWF (h.push (.submitted q)) →
      ¬ D.inDom (h.push (.submitted q)) → O.home₀ (O.orgRec (.submitted q)) = h →
      O.homeItem (O.orgRec (.submitted q)) = .record q → (origins of q's rows do not occur in h) →
      HomeEvidence h q →
      ∃ W₁, Inv fullInd (D.extend (h.push (.submitted q)) W₁ hh) O) ∧
    -- a record away from home: the transported step
    (∀ D t₀ y (hh : D.inDom t₀), Inv fullInd D O → CutWF (t₀.push (.submitted y)) →
      ¬ D.inDom (t₀.push (.submitted y)) → TransportReady D O t₀ (.submitted y) →
      (y is a theorem or erased opaque → HomeEvidence t₀ y) →
      ∃ W₁, Inv fullInd (D.extend (t₀.push (.submitted y)) W₁ hh) O) ∧
    -- a replayed block
    (∀ D t₀ b (hh : D.inDom t₀), Inv fullInd D O → CutWF (t₀.push b) → b is replayed →
      ¬ D.inDom (t₀.push b) → TransportReady D O t₀ b →
      ∃ W₁, Inv fullInd (D.extend (t₀.push b) W₁ hh) O) ∧
    -- queries, unchanged
    (∀ D h (hh : D.inDom h) obs, Inv fullInd D O → QueryEvidence h obs →
      QueryPostT h (D.world h hh) obs)
```

`TransportReady D O t₀ y` collects the hypotheses of R: both home cuts of `O.orgRec y` are in the domain, every origin of `home₀` occurs in `t₀`, the origins of `y`'s rows do not, and `ItemPlaced`, `RefsPlaced` and, for a quotient row, `CapturePlaced` hold between the home item and `y`.

*Proof.* First clause: `session_arms`, second clause, at `h`, with `HomeEvidence h q` for `RecordEvidence`: its constant case is the scoped `ConstEvidence` with `ConstNameOK`; its quotient case is the captured prerequisite occurrences with the raw premises of Q1 to Q4 and, for a member, vacancy; its block case is `HomeBlock`, from which the inductive theory's block arm, applied to `CheckedBlockC h q W syntax` at the diagram's world, returns `StepBlockC`. The session proof inspects the diagram only through `EnvWF`, the catalogue, the ledger and the coupling at `h`, reads tables only through T1 to T6 in the form of section 2.1, and carries `RealizesT` at older cuts untouched, so it holds with `RealizesM`, `CatOKM` and `CutSemM`; its quotient lemmas Q1 to Q4 are applied at the captured occurrences and T10's hypothesis 4 is replaced by Q of section 5 along the step. It returns `W₁` with `CutOKM` and `CutSem`; `Inv.home` at the new item is the identity morphism (`EnvMap.id`) with `Ext` read off the arm's `BindingsExtendT` (a one-step prefix adds exactly the heads outside its image, and each arm's world is T7's or T9's, whose decorations reflect); `orgInj` is the freshness hypothesis; `former` at a block's head is item 5 of section 8; old items by T23. Second clause: C1, X0, X1 as in R, and `StepT` at the new cut by X2 with RC for the body of a theorem or erased opaque. Third clause: R. Fourth: T22.

Two uses of the second clause. *A larger cut of the same input*: `y` is the home item itself, `ItemPlaced` is the identity relocation, and `RefsPlaced` is `capture_keep` at each retained row and site, whose hypothesis `SupportsKept` says the home contains every occurrence the row's operands and used spellings reach (section 8, item 1). The theorem's or opaque's body needs no second evidence here: the home step's own body reading transports by N2, the trees being the same. *A second build of content the selection identifies with an earlier one or with a leaf's*: `ItemPlaced` comes from the equality of the two encodings, and the body of a theorem comes from the second build's own evidence by RC.

## 8. What this plan needs from the refinement plan and the interface

1. `Origins` as the module interface constructs it (connected components of the plan-forced edges, with path independence and injectivity within a cut as its obligations): for the fixed prefix, selection, plans and roots, an origin for every item of every cut the diagram will contain, such that the origins of the rows of a cut are distinct, every item's home is a cut closed under the origins its own trees and its checker's footprint reach (so that `SupportsKept` holds at the home for each retained row and site), and homes are well founded (an origin's home contains only items whose origins come earlier in the construction order). The identifications are those the plans and qualified addresses force and their compositions, no others: two items have the same origin only when one is a replay of the other's section rows, a larger-cut occurrence of the same record, or a build whose section the selection matches to it.
2. Vacancy of a quotient member's role at every target predecessor where a member is introduced or transported (X0 case (b), T9). It is open pending the ruling on quotient admission.
3. `ItemPlaced`, `DeclPlaced`, `RefsPlaced` and `CapturePlaced` for every item away from home. Inside one input they are identity relocations with `capture_keep`. At a replay, `ItemPlaced` on the retained fields comes from the refinement's `ReceiverAt` compared with the selected node's `WriterAt` or leaf projection by determinism of `decodeSection`; `RefsPlaced` needs the source's successful bindings at the retained sites to be preserved by the receiver's registry lookups; `CapturePlaced` compares prerequisites the section does not record (a quotient row's kind string does not name its `Eq`), so the receiver row's capture is the placed image of the source's, which exists because the home contains the captured occurrences' origins and those occur in the receiver. For a second build they come from the equality of two encodings. `DeclPlaced` covers exactly the components of a submission that the format retains.
4. `HomeEvidence h q` at the home cut of every record at home, and at its own cut for a theorem or erased opaque away from home (only its scoped `ConstEvidence` is used there).
5. A settled safe block has at least one former, so that `0 < ι.nsorts` at its head (`HomeBlock.inhabitedFamily`; `block_header` refuses an empty block, `kernel/src/inductive.rs:494–497` at `3cedaf4a3f`).
6. For a selected external leaf: its slice cuts, their worlds and `Inv` restricted to them, as hypotheses. This is more than the signed root predicate states (environment formation, encoded rows realized, catalogue and ledger): it contains `CutSem`, hence the written constructor telescope with its support-restricted conversions and the map-stable projection-motive condition, and it contains the step relations of the leaf's blocks, which X2 needs when a local build takes a leaf's entry. Whether the signed predicate implies these, and whether two leaves that the selection forces onto a common product agree exactly after renaming, is open and with the coordinator.

7. From the inductive theory: its block arm returns the certified step `StepBlockC` of section 5, not only `StepBlock`.

## 9. Open points of this draft

1. The field tables of X2 are written against the signed definitions; the session interface's pure copies replace the block and delta arguments, and the tables must be re-read against them. Two cited analogues are not in the sources and are to be proved as stated: the `.type` form of the recursor and constructor head specifications under `mapHead`, and `posRuleRedexPiType` under `mapHead`.
2. Vacancy of a quotient member's role (section 8, item 2).
3. The inductive theory has to state that its block arm proves `StepBlockC` (section 5), and the inductive interface's stage coherence should take its certificates in the form of `ExprDenotesC`.
4. `PlacedDelta` is described in the module interface by its fields in words; PD is stated against that description and has to be re-read when the structure is displayed.
