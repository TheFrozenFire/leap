# Evidence for the inductive declaration arm

The inputs are a predecessor `Cut H` and a fresh `RecordView H` whose submitted value is an inductive block. The input cells for the original family and constructor signatures are `q.before`. The output cells for installed family, constructor and recursor declarations are `q.after`. Each prior container is read in its own placement and its own cells. The names, cells, tables, reading judgments, diagram and `BlockArm` are those of [the session interface](session-interface.md). This interface concerns a single successful, safe declaration. The frame for a refusal or a flagged declaration is in [the refinement](inductive-refinement.md).

## What survives a checker call

Keep the following independently indexed data. The original constructor order occurs in all three indices: first by family, then by constructor, then by written field. A local introduced while opening an expression is identified by its binder position after closing it. Names of older declarations in a substitution are resolved in the predecessor catalogue. A private family, constructor or recursor used by expansion is indexed by the registry member and its role. Equality of private occurrences uses those indices.

| Data | Source | Use in the theory |
|---|---|---|
| Common ordered universe parameters, common parameter telescope and its locals, per-former index telescope, result and index levels | The first former and the returned former checks | Form the predecessor telescopes of the positional block |
| Written source type of each constructor, its parameter-domain checks, result owner, universe instance, parameter locals, target indices and declared field count | Submitted cells and the constructor telescope | Connect the public constructor and its target to one family |
| For each expanded field, a finite sequence of head contractions and binder openings, ending in ordinary data or a recursive family application | Positivity traversal on the private expanded constructor or the ordinary block | Build the two field lists and their permutation, argument telescopes, target indices, and independence facts |
| Ordered registry of container specializations; a group boundary, member ordinal, level vector and abstracted parameter trees per entry; original and specialized constructor bodies | FIFO discovery and the prior container catalogue | Identify the positional auxiliary sorts and the substitution back to the public constructor |
| Original and restored occurrence types at the shared parameter locals | Full inference of the saved occurrence in the public family-only state | Type every parameter retained in a registry key, including an argument dropped by replacement |
| Elimination-level choice, per-field IH target and argument telescope, per-rule constructor label and source field count | Elimination check, generation and restoration | Compute the public recursor and the saturated redex for that rule |

The data for one constructor determine the order of its induction hypotheses: filter the written field list for the fields at which the positive traversal ends in a recursive family application. An IH records its target, its argument domains in binder order, and its target index trees under those binders. Record these even for a recursive field with zero arguments or a target with zero indices.

## Head exposure and field order

The registry is a `List DiscoverAuxEntry` in the pure copy of the signed discovery relation. Its public key is the existing `AuxSpecKey` with `containerOcc : Placement`, `containerSort : Nat`, `rawLevels : List RawUniv` and `abstractedParams : List RawExpr`. Each entry also supplies `specializedCtorBodies : List RawExpr`. A key describes the public occurrence. Internal term trees used to check fields also have free variables and therefore need the open syntax below.

```lean
inductive BlockRaw (H : Type) where
  | bound (index : Nat)
  | free (id : H)
  | sort (level : H)
  | const (name : H) (levels : List H)
  | app (fn arg : BlockRaw H)
  | lam (dom body : BlockRaw H)
  | pi (dom body : BlockRaw H)
  | letE (type value body : BlockRaw H)
  | proj (owner : H) (field : Nat) (subject : BlockRaw H)
  | natLit (value : Nat)
  | strLit (text : String)

abbrev OpenBinder (H : Type) := H × BlockRaw H
abbrev Member (p : Nat) (r : List DiscoverAuxEntry) := Fin p ⊕ Fin r.length

inductive FieldExit (H : Type) (p : Nat) (r : List DiscoverAuxEntry) where
  | ordinary
  | recursive (target : Member p r) (indices : List (BlockRaw H))
```

`TreeAt index cells e tree` is the structural cell derivation of `Terms/Arena.RawTermDenotes` on these constructors. A bound index or projection field is read at its natural value. A free node reads as the same local ID. For a dependent field the input to the walk is the tree **opened at the preceding field locals**. This makes its free-variable test a test of binding identity even when several locals share an annotation.

Use the following argument order. The pure copy of `Positive.PosWalk` reads projected nodes and levels in `cells` and resolves definition bodies in `rows`. Its reflexive constructor records `TreeAt` at the common endpoint. Its exposure constructor records both endpoint trees, a single `ExposeStep` and the walk from the contractum. Its peel constructor records the original Π node, its two child trees, the capture-avoiding substitution of the fresh free ID into the body, the two checks on the original domain and the `Unannotates` relation to the domain placed in `args`. Use the successful gadget checks to interpret that last relation. A walk alone does not classify the endpoint.

```text
FieldWalk index (cells : Cells H) (rows : H → Option (RowView H))
    (Avoid Indep : BlockRaw H → Prop)
    (start : H) (raw : BlockRaw H) (args : List (OpenBinder H))
    (stop : H) (tail : BlockRaw H) : Prop
```

For `.ordinary`, require `Avoid tail ∧ Indep tail`. The presentation is `bindRaw false args tail`. For `.recursive target indices`, require that the spine of `tail` is the constant at the expanded member `target`, at the shared level handles, applied to the parameter locals followed by exactly `indices`. Require the member's index arity, avoidance of the active family slots for each index, and independence from earlier recursive fields. Store the exit alongside this walk even when Rust returns `None` and drops its local list. Those locals still have witnesses in the returned loop derivation.

Use the finite `PosWalk` relation from `Layered/Check/Positive.lean` over the cell and row views. A step at the head contracts a lambda applied to an argument, a let, or a safe predecessor definition with its supplied universe vector. A binder step opens a written Π with a fresh local and records the original domain, its unannotation and the opened body. Project the free locals of a field to positions in the public telescope. An independence test excludes the **earlier recursive positions**; it allows earlier ordinary positions and the field's own opened argument locals in its terminal indices.

On an ordinary exit, retain the clean terminal tree and every domain already peeled. Closing the accumulated argument locals recreates a Π telescope over that tree. Use the definition equality from each exposure in reverse order, under the binders traversed. This gives the conversion between the written field domain and a presentation independent of all earlier recursive fields. On a recursive exit the remaining tree has exactly the active head, the shared universe parameters in order, the shared parameter locals in order, and the prescribed number of target indices. Every target index is active-free and independent of earlier recursive fields. The proof of the typed exchange must apply the stable partition to the *clean presentation*, then transport its relationship with the original field by these conversions. A cleanliness test on the last expression visited does not prove that the original expression was syntactically clean.

## Container specialization and replacement

Use the following two graphs for the syntax shared by the refinement and theory. `P : List (OpenBinder H)` is the outer parameter telescope opened by `Nested::new`. At earlier positions its domains may mention the preceding parameter locals. `apps` folds to the left. `openPis` consumes one literal Π per supplied argument, substituting it capture-avoidantly in the remaining body at each step. An empty argument list returns the input tree.

```text
SpecializeMember P psC us ds stored specialized :=
  ∃ levelCopy body,
    CopyContainerLevels psC us stored levelCopy ∧
    openPis levelCopy ds = some body ∧
    specialized = bindRaw false P body
```

Here `stored` is the stored type of the member or of its constructor at the predecessor placement. Read it with that row's cells. `ds` are the registry key's parameter trees opened at the free IDs of `P`; their order is the container's parameter order. Substitute levels **before** introducing `ds`, which already use the outer block's universes. `CopyContainerLevels` is the graph of the chosen nested-copy operation and carries its substitution law in `Metalean.Level`. Use the formula once for the former and once for each constructor with its own stored type and universe parameter list. A successful `check_formers_and_domains` returns the typed type and the index telescope in the predecessor for **every** expanded former, including these auxiliary formers. Its specialized constructor body is the input to replacement. The old constructor's written field ordinal is preserved: consume the literal container parameter prefix, follow the remaining literal field Πs, and identify the final family-application spine. Universe and parameter substitution preserve those Π constructors and the constant at the head of the result. Replacement recurses into each Π domain and body while preserving each outer Π. This gives the written field bijection on each auxiliary member; the predecessor decoration separately gives its positional bijection.

Enrich the pure FIFO expression step with the rewritten output tree. Call the graph `ReplaceBody containers P blockLevels cb e r₀ queue₀ out r₁ queue₁`. The two registry/queue pairs are the input and output states of `DiscoverExprStep`. Opening the primary constructor's parameter prefix at `P` supplies `e` with `cb = 0`. Open the same prefix on a specialized auxiliary constructor when its FIFO work item is visited. A family occurrence or private head in `out` uses its declared slot or abstract member index. Compare the latter with concrete nodes through an injective map from the registry indices to the fresh private slots. The graph has these equations.

- On a hit decompose the spine into the container constant, its parameter prefix `ds` and its remaining arguments `as`. Use the existing registry entry for that public member, or allocate all siblings contiguously and select its member ordinal. Return `apps (apps (privateFamily a blockLevels) (P.map (fun b => free b.1))) as`, with the same trailing argument trees. A hit stops this traversal at the whole spine. The queued work consists of the siblings' specialized constructor bodies, in order.
- On a miss, visit application children left to right, binder domain then body, or let type, value then body; increment the local depth only in the binder body. At a projection visit its subject and copy the owner and field. Other leaves copy through. Each successor traversal receives the registry and queue returned by the preceding child. Rebuild the node from the returned children. Prove by induction that forgetting `out` recovers the approved discovery relation on its public input.
- For each complete constructor return `bindRaw false P out` as its expanded type, paired with the original submitted type or its named `SpecializeMember` source. Preserve the ordinal even for constructors with zero fields. Shared parameter annotations on this reclosure come from the first former. The submitted constructor's own parameter domains have a separate conversion at the shared locals. In the zero-auxiliary branch generation uses the original constructors, so this conversion is required even if replacement found no hits.

For comparing a restored constructor *body* with the source, the induction on `ReplaceBody` substitutes each private family's public template at the restored parameter arguments and reapplies the trailing spine. At a hit the block parameters are precisely the locals in `P`; the template substitution recovers `ds`. At a miss use the induction on the children and commutation of substitution with binder opening. This comparison concerns bodies below the shared parameter prefix. For generated recursor types and rules use the actual `restore_binders` equation: open exactly the first `P.length` Πs or λs, restore the body, and close with the recorded parameter domains. A private constructor uses its own old constructor name and the *container's* universe vector; a private recursor uses its numbered public name and the *recursor's* supplied universe vector.

## Inference at a stage

Formers are checked in the predecessor. For each eligible diagram in `BlockArm`, specialize these checks to its `EnvWF`, `CatOK` and `CutSem`, and the predecessor's public table. The results are readings of the submitted former types, including any WHNF steps used to find the binders, and convertible types for the constructor parameter domains at the same shared locals. The constructor phase may then introduce families as temporary axioms of these well-formed signatures. Instantiate the family-axiom construction separately for the public formers and for the expanded private vector. The predecessor signatures available in each instantiation are the same; the newly declared heads and their number differ.

The constructor evidence records typing at each binder and of the complete original type. It also records the positive traversal of the expanded type and the conversion justifying the returned shape. An occurrence checked after private generation is read under the public family-only table. Transport the family-axiom results into `stageFRules` through substitution of the family heads. The construction of `InductiveBlockWF` uses these results before extending the logical environment. In particular a type inference result under a completed unrestricted environment cannot be used to justify its own formation.

For constructor and recursor generation retain the terms of the successful construction in a presentation over the public or private head indices, including their binder annotations. Where a checker result is interpreted in the logical inductive extension, its head rules are those of that stage: families in `F`, families and constructors in `C`, and those plus ruleless recursors in `R₀`. A derivation under unrestricted rules cannot simply be reindexed to one of these rule sets. Derive the generator's restricted typings from its typed operands and the construction of each term, or establish that a projected checker derivation used only the permitted rules. Equality of the physical stores alone supplies no such derivation.

## Generated operations

```lean
structure GeneratedMember (H : Type) where
  name : H
  universes : List H
  type : BlockRaw H
  owner : H
  nparams : Nat
  nindices : Nat
  nmotives : Nat
  nminors : Nat
  k : Bool
  rules : List (H × Nat × BlockRaw H)

abbrev GeneratedPackage (H : Type) := List (GeneratedMember H)
```

`GenerateViews` is the graph of the following term construction on the opened binder lists. It is indexed by the primary count and registry, the two universe vectors (block and recursor), ordered family and constructor names, per-member index binders, each constructor's return indices, and its fields and walk exits. Its output is a `GeneratedPackage H` ordered by `Sum.elim Fin.val (fun a => p + a.val)` on `Member p r`. Use a fresh local ID when a binder enters a telescope. Results after binding are invariant under a simultaneous renaming of those local IDs. The input equation for opening a recursive shape substitutes the generator's parameter and prior-field locals into the closed shape from the positive walk. The fresh argument binders are taken from the reopened shape, in order. This equation is needed when the checking and generation engines use different local IDs.

In the following equations a list in application position denotes left-associated application; a binder list in Π or λ position denotes `Bind.bindRaw` over the ordered pairs of local ID and annotation. For member `j`, write `Xj` for its index binders and let `zj` have annotation `Fj.{blockLevels} P Xj`. The motive binder `Mj` has annotation `Π Xj zj, Sort elim`. For constructor `c` of `j` with written fields `f` and return indices `is`, its minor binder has annotation `Π f ihBinders, Mj is (c.{blockLevels} P f)`. Take one IH binder at each selected field, with annotation `Π x, Mtarget indices (f[k] x)` in that field's argument context. Member `j`'s recursor has type `Π P M m Xj zj, Mj Xj zj`. Its metadata counts the lengths of those same lists; its universe names are the block's names prefixed by the fresh elimination parameter exactly when large elimination is selected. In the generated group `k` is the result of the singleton, zero-level, single nullary constructor test. Restoration maps this metadata's names, recursor type, rule labels and RHS trees by the same registry. Compare the public output with the installed rows by tree decoding in the return cells, including the actual rule order.

For one rule write `P` for the parameter locals, `M` for the complete ordered list of motive locals, `m` for all minor locals and `f` for the written fields of this constructor. For a selected field at position `j`, let `x` be its argument locals, `i` its target indices at those locals, and `r` the recursor at its target. The two term constructors below use the universe vector of the generated recursor, left-associated application, and abstraction over each named list in its displayed order.

```text
ih(j) = λ x, r P M m i (f[j] x)
rhs   = λ P M m f, m[globalMinor] f (ih(j₀)) … (ih(jₖ₋₁))
```

In the first equation an empty `x` leaves the field itself as the major. In the second equation an empty list of recursive fields appends no induction hypotheses. `globalMinor` counts constructors of preceding primary and auxiliary members and then the preceding constructors of this member. It indexes the same minor in the generated type and in every rule. Close free locals simultaneously in each telescope. Under the IH's argument lambdas a public field at position `j` is read at de Bruijn offset `x.length + f.length - 1 - j`; the argument at position `k` is read at offset `x.length - 1 - k`. Apply restoration to the labels, types, domains, index arguments and recursive calls of private recursors. The equations relate actual cells to the output of this construction before conversion. They permit a separate theory proof of the rule's typed equality to the saturated redex.

## From a generated tree to the two rule judgments

Use one successful expanded walk per written field. At a primary constructor the stable partition of these fields gives the positional ordinary and recursive field lists. At an auxiliary constructor the positional fields are **the predecessor container's fields** at the registry entry's levels and parameter readings. Use that container's installed permutation for the field variables. The expanded walk chooses the fields that receive IHs in this specialization. A container's originally ordinary parameter field can receive an IH. Record its position by applying the inverse container permutation to the written position. Prove that the selected positions are distinct and that sorting them by the forward permutation gives precisely the generator's ordered IH list. This establishes the indexing by `publicIhCoreIdx` for both sorts of member.

1. In stage `C`, build the reading of `Π P M m Xj zj, Mj Xj zj` in binder order. Use the transported former readings for the parameter, index and major binders. For each minor, instantiate the two substitutions of `TypedFieldExchange` at the recursor universes and weaken them across the motive and preceding minor binders. They type the field variables at the positional constructor's successive domains and carry its target indices into the written context. For a primary constructor, `ctorDF` uses those typings, the formation of the ordinary and recursive field domains, and formation of the result family. For an auxiliary constructor use the *old* constructor with the registry levels and parameter applications. Saturating its public constructor specification applies the old permutation. Close the fields and IHs with Π formation and conversion at each binder, yielding the public minor type. This constructs the recursor signature at a sort and converts it to the type of `recrHeadSpecWithPerm`. Stage `C` can form this signature before any recursor term is typed.
2. In `R₀`, type the recursor term that a recursor-name cell denotes. Under its public telescope, each core minor is a lambda over positional fields and IHs. Apply the public minor variable to the fields in written order and to the IHs in `publicIhOrder`. The two field substitutions and each IH field's domain conversion type this adapter. Instantiate `recrDF` with these adapters, the typed parameter and motive variables, the indices, the major and the block's elimination permission. Its motive-result premise follows by dependent application. Abstract to obtain the closed recursor term. For each generated IH open its argument binders, use the field conversion to type its major applied to those arguments, and apply the target's closed recursor to the forwarded prefix, target indices and that major. Close its argument binders again. Apply the selected minor to the public fields and these IHs, then abstract the entire prefix and fields. This gives the reading of the actual RHS at `publicRuleRedexPiType`. All uses of a new recursor in this construction are typings through `recrDF`.
3. Supply the universal part of `TypedRead` at the rule set of the judgment. For generated binders and applications carry coherent readings of their children through context conversion and dependent congruence. A source subterm may contain a projection with hidden parameters or a let binder. The general coherence induction must carry two local telescopes and their substitutions, and in the projection case recover equality of the hidden parameters *at that stage*. The unrestricted proof `exprDenotes_unique_defeq_gen` in `SpinesAndCheckRules.lean:241` identifies the needed inversion, uniqueness and selector-congruence steps. Its restriction to these stages is a proof obligation. For the completed `.all` reading, weaken the chosen denotation and typing, then apply unrestricted coherence to each alternate reading permitted at `.all`.
4. Prove the final equality in the open `publicRuleRedexCtx`. On the installed side, saturating the RHS with its context variables β-reduces its outer lambdas to the selected minor on the written fields and generated IHs. On the symbolic side apply `publicRule_iota_sound_primary` or `publicRule_iota_sound_aux` in `InductiveBridge.lean:9501,9631`. Their premises include the typed public redex, typed minor adapters, parameter, motive and field typings and `RecAllowed`. At a primary rule also supply the ordinary-field substitution and the sort of the iota result. At an auxiliary rule use the specialized old constructor for the field premises. These lemmas compute the redex to `iotaRhs` or `auxIotaRhs` using the adapted minor. β-reduce that adapter. The inverse field permutations cancel and the IH variables occur in the order established above. For each IH compare below its entire argument telescope, saturating the target recursor specification at the same prefix, indices and field application. Use the walk conversions at its domains and indices. The two sides then have typed equality to the same minor application at `publicRuleRedexRet`. The new block's iota rule enters only on this completed symbolic side.

For the pre-conversion test, construct the IH domain and index trees independently of the installed RHS. Open the saved field shape with the generator's current parameters and field locals, read its argument domains at successive binder depths and its indices under all those binders, then perform restoration and closing with the same outer locals as the rule. The cell-to-tree comparison with the installed RHS supplies `ExprTreeEq` at these witnesses. In the signed `GeneratedRecCorresp` the local existential over `ihSpecs` constrains their lengths. Its projection forgets their source. A separator that supplies fixed witnesses to `OrientedRuleRhs` tests the inner predicate.

## Two statement boundaries

**Discovery.** Raw equality on submitted specializations retains the order of operands in universe trees. A generated specialization is the output of level instantiation on a predecessor constructor followed by term parameter substitution. The signed `rawUnivSubst` and the kernel's `instantiate_levels` disagree about rebuilding maxima. For `PC.{w} α` and a container `D.{u,v} α` with field `PC.{max u v} α`, specialization at `u = v = 0` yields distinct raw trees `max 0 0` and `0`. That difference can change reuse of an already allocated auxiliary. The level-instantiation operation in the discovery interface requires a statement decision. The separate public-name issue in `DiscoverExprStep` concerns the three occurrence guards: the worklist scans public constructor bodies and their public specializations, and an ordinary submitted name such as `_aux_0` may denote a predecessor declaration.

Three accepted specialization cases distinguish the choice of reconstruction. A copied `max 1 2` beside a submitted `2`, a copied constant with level vector `[max 0 0, u]` at `u := 0` beside the submitted `[max 0 0, 0]`, and a copied `max u u` under same-name substitution beside a submitted `u` each produce three auxiliaries in Leap and two in stock 4.35.0 using fresh stock parameter objects. A raw `max 0 0` on a constant with no parameter survives in both kernels. Leap checks the polymorphism of the expression and skips whole-expression identity substitutions. Stock preserves parameter-free level subtrees and otherwise uses its update and smart constructors. Its unchanged-child test uses object identity. A tree-only stock-targeted specification must state its choice on a structurally equal replacement parameter with distinct possible object identities. The choice applies to the two copies of prior family and constructor types. The submitted key and the final lookup still compare raw trees structurally.

**Positional rule typing.** The installed RHS uses the public field order. For `T.mk : T → Nat → T`, its two field domains are `T` and `Nat`; the field domains in `posRuleRedexPiType` are `Nat` and `T`. The exchange between the open contexts does not identify the two closed Π-types by conversion. The full correspondence already checks the RHS at the public redex type. The proposed positional amendment retains the positional block denotation and uses the installed decoration and public redex type for typing the unchanged RHS.

**Source of IH witnesses.** The following is a proposed amendment to the oriented rule clause. Keep recursor signature formation and comparison at their stated stage conversion. In the full arm bind one source presentation for the submitted block, its prefix catalogue and the FIFO registry. Share it between submission and generated-package correspondence. Its field presentations come from the original constructor trees after expansion for primary members, and from the predecessor constructor trees after specialization and expansion for auxiliary members. An independently computed list of IH domain and index trees for each rule must exist before that rule's cells are inspected.

```text
∃ presentation,
  SourceFieldPresentations predecessor submitted registry presentation ∧
  ∀ idx c, ∃ handles,
    (∀ q, decodePostTrees (handles q).1 = some (presentation.domains idx c q) ∧
          decodePostTrees (handles q).2 = some (presentation.indices idx c q)) ∧
    OrientedRuleRhs decor after recNameFor psRec idx c handles (ruleAt idx c).rhs
```

These formulas describe the replacement for the `ihSpecs` conjunct with the other row, level and typed premises in their original scopes. `decodePostTrees` traverses cells to structural expression, name and ordered universe trees. `SourceFieldPresentations` reads only the prefix and submitted trees. It expands according to the agreed registry and opens the constructor's literal parameter and field binders. On a safe success the field loop has the following priority.

1. An independent term free of all expanded family occurrences returns ordinary before any contraction. Occurrence tests include projection owners and resolved literal supports.
2. On the maximal head spine, a λ with at least one argument contracts with the first argument. A let substitutes its value into its body. A safe, total definition with matching level arity substitutes the supplied levels into the stored body. Reapply the remaining arguments in order. Repeat the loop on the resulting tree.
3. At a Π require the original domain to be independent of earlier recursive locals and free of all active members. For the new local strip the outer canonical gadgets to a fixed point, keeping the argument of a unary gadget and the first argument of a binary gadget. The name lookup and canonical-body tests fix the gadget set. Open the body with that fresh local.
4. A recursive exit has the active head at the required level vector, shared parameter locals and full index arity. Its indices avoid all active members and the application is independent of the earlier recursive fields.

For each selected field, reopen the saved shape at parameters and earlier written field variables. The IH domains and indices exclude every expanded member. In particular restoration leaves their private-family-free syntax intact; private constructor and recursor names are unavailable in this stage. Close the tree of the domain at binder `k` in context `P M m f x[0:k]` and each index in `P M m f x`. Bound-variable numbering thereby includes the later written fields and the entire motive/minor prefix. Compare after renaming temporary locals by these positions. Prove `SourceFieldPresentations … p₁ → SourceFieldPresentations … p₂ → p₁ ≈ p₂` by induction on a successful run. Here `≈` compares the closed expected lists at every selected position. Each guard, head contraction, specialization, gadget step and binder operation must determine its output at the comparison used for that list.

The comparison on ordered universe trees is a separate choice within the amendment. Exact raw comparison preserves the paper's stated comparison for generated rules. It requires two structural equations. For the nested copy use the chosen discovery policy. For δ in the positive walk use ordinary `Terms::instantiate_levels`. This operation keeps the whole body at empty or same-name identity substitution and keeps each nonpolymorphic expression subtree. At a polymorphic sort or constant, recursively substitute every level argument. Zero gives zero, a parameter gives its replacement if present, and successor rebuilds successor. For max, left zero or equal child handles give the right operand, right zero gives the left operand, and the remaining case rebuilds max. For imax, right zero gives zero, left zero or equal child handles give the right operand, a definitely positive right operand gives the ordinary max construction and the remaining case rebuilds imax. A pure raw-tree implementation of these equations owes a reachable-arena proof for each use of handle equality, including zero and equality of recursively rebuilt children. The interner's theorem that returned handles have the requested cells is insufficient by itself. The pointwise-level alternative compares the same expression constructors, names, binders and literals, but identifies levels with equal readings at all valuations of the rule's ordered universe parameters. For this comparison use `LevelMapped` in `ExposeStep` and prove determinacy up to that equivalence. Both choices keep raw structural keys in discovery.

The proposed separator fixes the submitted field whose expected index is node 0, changes the installed index to the well-typed let alias at node 15, and quantifies over all witnesses allowed by the package clause. The decoded let root cannot equal the source sort root under either level comparison. A second separator distinguishes the choices by changing a level from `u` to `max u u` inside an otherwise identical index tree.
