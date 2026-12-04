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

## Two statement boundaries

**Discovery.** Raw equality on submitted specializations retains the order of operands in universe trees. A generated specialization is the output of level instantiation on a predecessor constructor followed by term parameter substitution. The signed `rawUnivSubst` and the kernel's `instantiate_levels` disagree about rebuilding maxima. For `PC.{w} α` and a container `D.{u,v} α` with field `PC.{max u v} α`, specialization at `u = v = 0` yields distinct raw trees `max 0 0` and `0`. That difference can change reuse of an already allocated auxiliary. The level-instantiation operation in the discovery interface requires a statement decision. The separate public-name issue in `DiscoverExprStep` concerns the three occurrence guards: the worklist scans public constructor bodies and their public specializations, and an ordinary submitted name such as `_aux_0` may denote a predecessor declaration.

**Positional rule typing.** The installed RHS uses the public field order. For `T.mk : T → Nat → T`, its two field domains are `T` and `Nat`; the field domains in `posRuleRedexPiType` are `Nat` and `T`. The exchange between the open contexts does not identify the two closed Π-types by conversion. The full correspondence already checks the RHS at the public redex type. The proposed positional amendment retains the positional block denotation and uses the installed decoration and public redex type for typing the unchanged RHS.
