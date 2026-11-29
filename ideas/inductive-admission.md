# Admission of inductive blocks and quotients

## Goals

Goal 1, fast building and checking, and goal 5, the formal theory of Lean. The Rust kernel and the verified Lean kernel should admit the same inductive blocks and quotient declarations, for a stated reason at each step. Admission is specified on the submitted terms, so that neither implementation is the definition of the other. The rules accept what stock exports and the supported typed-entry producers contain, within the recorded kernel deviations, and are otherwise as strict as is simple to state and prove (`kernel/README.md:26`, `bench/lean-tests/deviations.tsv:7-8,16`, `kernel/REPORT.md:83-89`).

## Sketch

Admission takes a predecessor environment and a submitted block and returns a public package: the families, the constructors, and a generated set of recursors with their computation rules. Thirteen steps decide it, and each names the term it examines. That is the type as written wherever stock Lean also looks at the written term (uniformity, constructor telescopes and results, nested-occurrence discovery, auxiliary keys, metadata flags), a certified weak head normal form where real declarations need one (former tails, positivity), and conversion only for shared parameter domains. Universe levels are imported as written, compared structurally where syntax is compared and semantically where types are checked. The kernel generates every recursor type and rule. An export's recursors are claims compared structurally with the generated terms, and only the generated rules are installed. Quotient components extend a checked earlier equality package, and a fixed manifest of builtin names is enforced on both lanes. Each step states what it supplies to the soundness argument and the real input that prevents a stricter rule.

## Builds on

Project citations are pinned to leap `834888928a`, with the Rust structural-rule change cited separately at `0c199e4aac`. Bare Rust paths are relative to `kernel/src/`, bare Lean value-kernel paths to `kernel/verification/metalean/Metalean/Checker/Value/`, and `Export/` to `kernel/verification/metalean/Metalean/Export/`. Stock Lean citations are to `v4.35.0` (`eb6cafb729` at `/home/agent/code/leap-scratch/lean4-src`), written `stock src/kernel/...` (or `stock ...`). Static export counts use `/home/agent/code/leap-scratch/kernel-deps/{aeneas,comppoly,compstark}.ndjson` (Lean `4.35.0`), `/home/agent/code/leap-scratch/kernel-data/arena/_build/tests/{init,mathlib}.ndjson` (`4.34.1`), and `kernel/pgo/init-prelude.ndjson.gz` (`4.34.1`). The upstream exporter pin is `leanprover/lean4export@5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe`; `upstream Export.lean` refers to that file. The per-block conditions M1–M8, use-site rules M9 and installed witness M10 are in `ideas/nested-inductive-metatheory.md:199-233`, the set-model conditions in `ideas/nested-inductive-consistency.md:23-33`, the soundness theorem `checkGeneralInductive_sound` in `CheckSound.lean:3546-3566`, and the closed deviations (indexed-family projections refused, no `debug.skipKernelTC`, theorem opacity, polymorphic `ι`-η only at positive result sorts, fixed `DEPTH_LIMIT`) in `bench/lean-tests/deviations.tsv:1-18` and `kernel/REPORT.md:83-89`.

## Open questions

- Producer key fidelity. Compare pre-kernel and decoded key partitions, ordinals and restored syntax when specialization rebuilds level nodes or export erases `MData` or `let.nonDep` (`stock src/kernel/level.cpp:301-339`, `stock src/kernel/expr_eq_fn.cpp:72-84,98-110`, `upstream Export.lean:130-151`).
- Paired structural equality of complete generated types and rules. A differing binder domain, recursive call or universe tree is visible under `eqProj`. Compare first differing nodes in the acceptance experiment.
- Consistency at valuations where the common result level vanishes. Prove public formation correspondence and membership induction for the erased specialized container (`ideas/nested-inductive-consistency.md:27-31,137-138`). The current positional consistency check requires `1 ≤ L` (`Check.lean:1154-1159`).
- Agreement of source `only_prop` with the positional `largeElim` on admitted blocks, including potentially proof-valued recursive fields and recovery of ordinary fields from indices (`Raw.lean:63-66`, `Syntax.lean:694-712`, `stock src/kernel/inductive.cpp:522-577`).
- Whether a well-typed, positively presented block can trigger either unsupported-fragment guard in §7. Compare each guard on matching public presentations. Passing finitely many fixtures cannot prove redundancy (`inductive.rs:2119-2236,3992-4002`, `Check.lean:1061-1068`).
- For the project owner: the reserved-name policy. §13 applies the 23-name manifest to both lanes, which is what the Rust kernel does. The alternative reserves only what the quotient and literal machinery needs and leaves prelude hygiene to an axiom audit.
- For the project owner: which unsupported outcomes a release may ship while certification is incomplete (possibly-zero nested blocks in the Lean kernel, the two guards of §7), and whether the compatibility promise covers hand-built calls of the typed entry beyond what stock elaboration and the project's tests submit.

## Admission judgment, outcomes and worlds

`Admit(E, lane, D)` is a fresh safe extension on resolved terms; `lane` is typed or export. `E` retains original and installed public signatures, ordered membership, visibility and certified operations. Success returns the public formation clauses in source order, the positional translation with its typed field exchanges, the canonical visible operations, and `E₁`. Reject malformed syntax or a failed source condition. Report an unsupported class or exhausted budget separately; neither decline certifies malformedness or well-formedness. Commit all members together.

`eqProj` compares expressions structurally after ignoring binder names and binder information, removing `MData` and clearing `let.nonDep`. Preserve all λ/Π/let domain annotations, de Bruijn variables, resolved names, argument order, literals and projection owners/indices. Resolve level binders to positions and compare ordered level trees (§11). Resolve and validate source syntax and references before erasure. The default exporter can lose distinctions present in stock's own key comparison (`upstream Export.lean:35-42,130-151,229-233`, `stock src/kernel/expr_eq_fn.cpp:72-84,98-110,123-132`).

Use `E` for formers and shared parameter domains. `F` adds the current family constants only, for original constructors and dropped container arguments. In `F` no new constructor, recursor, projection, structure η or K computation is available. `C` adds constructors, for recursor signatures. `R₀` adds all generated recursor types, with every new primary or auxiliary ι, K and recursor-on-η shortcut disabled, for typing oriented rules. Current projection and structure-η privileges remain unavailable during staging. Scope reduction caches to the permitted rules. Use analogous private worlds on the expanded block. Publish the verified reductions together. `checkGeneralInductive_sound` assumes predecessor `EnvWF`, denotation, valid acceleration and successful positional checking. Its conclusions include `InductiveBlockWF` (M1–M8), `RecBindersSmall` and a well-formed denoting extension. Each source check below contributes evidence to the separate refinement from submitted syntax (`CheckSound.lean:3546-3556`, `ideas/nested-inductive-metatheory.md:214-233`).

| Step | Rule | Term examined | Lean kernel today (`834888928a`) | Rust kernel today (`834888928a`) | Change |
| --- | --- | --- | --- | --- | --- |
| 1. Names and reservation | Nonempty block, distinct `ps`, pairwise fresh formers, ctors, and all generated `I.rec`/`first.rec_1..N` even if omitted; no `_nested` root on names or in terms; consistent safety; safe dependencies only | Raw names and raw ASTs | Reserves formers, ctors, and supplied `recs` only (`Raw.lean:129-136,885-894,1221-1236,1811`); screens `_nested` on decl names and ind/ctor terms | Reserves primary `I.rec` upfront (`inductive.rs:740-755`) and tests numbered names against the environment (`inductive.rs:2246-2265`); the block guard screens former/ctor names and types (`inductive.rs:718-731`) | Lean reserves omitted `I.rec`/`first.rec_i` and checks `_nested` on all decl terms; Rust checks `first.rec_i` upfront and `_nested` on ordinary decls |
| 2. Formers and parameters | Type each former in `E`; `np` literal `Π`s on first former and every ctor; later formers, indices, and final `Sort` by typed WHNF in `E`; type and compare all candidate parameter domains by conversion in `E` at shared locals; strip verified canonical annotations on opening | First former's `np` binders as written; remaining formers/tails by WHNF in `E` | Uses βδζ-only `takeForallsWhnf`/`peelForallsWhnf` on all formers including first params (`Raw.lean:565-581,911-946`) | Literal `param_locals` on first former (`inductive.rs:1974-1985,2075`); full WHNF + `unannotated` + `defeq` (`inductive.rs:298-362,1048-1074,1298-1341`); ctor comparisons use the family stage (`inductive.rs:940-951,1200-1222`) | Lean peels first former's `np` params literally and uses full kernel WHNF on remaining former tails and indices; both enforce `E` scope on written ctor parameter domains |
| 3. Uniformity | Walk whole written ctor signature (including param domains and dead `let`s): maximal `I.{ls} args` at depth `d` has positional `ls`, `d ≥ np`, `args.len ≥ np`, `args[i] = #(d-1-i)` for `i < np`, recurse into trailing args; reject own `Proj` and literal deps | Written ctor types before any reduction | Matches walk except omits literal-expansion dependencies (`Raw.lean:643-673`) | Matches walk including `NAT_LITERAL_NAMES` and 10-name `STRING_LITERAL_NAMES` (`inductive.rs:139-194`, `term.rs:57-73`) | Lean adds `Nat` and `String` literal dependency checks |
| 4. Constructor and result | Type original ctor in `F` (and temporary copy in temp `F`); peel only literal outer `Π`s (`arity = np + nfields`); check candidate param domains and their conversion in `E`; written codomain is `owner.{ps} P indices` with indices free of active families and recursive fields | Literal `Π` spine and written return spine | Literal `Π` peel and written return head (`Raw.lean:958-965,1015-1027`); `ordCtx` excludes rec-field refs | Literal `Π` peel (`check.rs:297-313`, `inductive.rs:1190-1267`) and written `ind_app` (`inductive.rs:195-221`); no explicit rec-field independence on target indices | Rust adds explicit `independent` on ctor target indices |
| 5. Positivity and exchange | On expanded signatures: syntactically active-free and rec-independent field is ordinary immediately; else certified full WHNF in family-only world, independent `Π` domains, leaf either independent ordinary (reabstracting peeled binders) or saturated active head with independent indices; supply inverse typed field exchanges | Field domain as written, then certified full WHNF when needed | Uses βδζ-only `peelForallsWhnf` (`Raw.lean:548-581,976-1014`) and `ordCtx` reindexing (`Raw.lean:1172-1207`) | Certified full WHNF (`ck.reduce` + `ck.certify`) and `independent` (`inductive.rs:226-270,1229-1254`) | Lean replaces βδζ-only `peelForallsWhnf` with certified full WHNF in family-only world; both certify inverse field exchanges |
| 6. Nested discovery | Open `np` ctor params, walk remaining written source body; at outermost `C.{ls} d_0..d_{m-1} is` with prior inductive `C` and active occ in `ds`, require `ds` closed over outer `P`, require owner-prefix ctors on all copied siblings, replace and stop (leaving `is` untouched); repeat FIFO on specialized source ctors; type dropped `ds` in `F` | Post-parameter written source bodies of primary and specialized container ctors | Primary scans param domains too (`Raw.lean:815-870,958-961`); aux BFS WHNF-peels positional fields (`Raw.lean:1029-1145`), no prefix check | Primary and aux both walk specialized source ctors, stop at hit, enforce owner prefix (`inductive.rs:2099-2115,2421-2480,2587-2627`) | Lean retains source ctor types, opens `np` params first, runs syntactic source BFS, and checks owner prefix at copy time |
| 7. Keys and numbering | Key `(C_id, member_ord, raw_ls, struct_ds_over_P)`; allocate all `C.all` siblings contiguously on first miss; drain FIFO; assign `first.rec_1..N`; require finite positive presentation (`group_order`/`has_own_prefix` as unsupported declines; view caps as resource declines) | Raw specialized param trees and raw level vectors | Keys on translated `KExpr`/`FLevel` (`Raw.lean:676-697`); `checkPosGraph` (`Check.lean:1061-1068`); view 257 declines (`Raw.lean:1033-1037`) | Structural key (`nested_key.rs:8-64`, `inductive.rs:2441-2465`) over stored levels; `group_order`/`has_own_prefix` (`inductive.rs:2119-2236`) | Lean uses raw source key and adds the two conservative unsupported declines; Rust stops simplifying imported levels (§11) |
| 8. Universes and elimination | One semantic `L` for all primary and copied formers (and restored instantiated view sorts); global field disjunction `L ≡ 0 ∨ b ≤ L`; admit homogeneous nested `Prop`; `only_prop` on expanded block; `K` on singleton expanded zero-level one-ctor zero-field block | Inferred sort levels (semantic `≡` and `≤`) | Checks `M6` (`Check.lean:520`), `1 ≤ view ≤ L` for nonempty views (`Check.lean:858-860,995-999`), and `1 ≤ L` (`Check.lean:1156-1159`), rejecting nested `Prop` and permitting a smaller positive view at this test | Enforces `level_eq(view, L)` (`inductive.rs:1069-1071,2558-2561`), global `L ≡ 0 ∨ b ≤ L` (`inductive.rs:1224-1228`), and `index_level` check (`inductive.rs:2562-2566`); accepts nested `Prop` | Lean requires `level_eq(view, L)` and declines uncertified possibly-zero nested blocks distinctly pending certification at all valuations |
| 9. Metadata | Compute `isRec` across all outer `Π` domains of expanded source ctors before positivity WHNF; `isReflexive` from literal `Π` domain with active occ; derive `all`, `cidx`, `nparams`, `nindices`, `nfields`, `numNested`, `numMotives`, `numMinors`, `k`; verify all supplied export fields | Expanded source ctor syntax before positivity WHNF | `isRec` skips param domains (`Raw.lean:971`); `isReflexive` uses peeled `krfA.tele` on container rec fields (`Raw.lean:1097-1102`) | `isRec` scans all outer `Π` domains (`inductive.rs:1076-1091`); `isReflexive` scans post-param fields (`inductive.rs:1206-1223,1236-1238`) | Lean computes both flags on expanded source syntax; Rust may keep its field-only optimization once §2's predecessor-scope invariant is established |
| 10. Recursor types and rules | Generate canonical motives, minors, IHs, types, and oriented RHSs; restore and type in `C` and `R₀`; on export require `eqProj` structural equality of both supplied rec types and rule RHSs (after positional level renaming) and install only generated rules; allow closed duplicate-free subset | Generated syntax in `C`/`R₀`; supplied export syntax by `eqProj` | Translates rec type in `stTypesCtors`, types the recursor at it in `E'`; checks rule RHS against `λ => redex` in `E'` with `ι` enabled (`Raw.lean:1499-1654`); executes canonical `ι` | At `834888928a` falls back to conversion for differing terms in the enabled environment and installs supplied RHS (`inductive.rs:1768-1960`); at `0c199e4aac` structural RHS with handle equality at level leaves, type conversion fallback (`0c199e4aac:kernel/src/inductive.rs:110-135,1889-1914`) | Both compare supplied types and RHSs by `eqProj` with structural levels and install generated rules; Rust checks types in `C` and requires its level comparison to respect structural trees |
| 11. Levels | Import raw level trees verbatim (`0`, `param`, `succ`, `max`, `imax`) on both lanes; structural comparison for keys and generated terms; semantic `≡`/`≤` for typing; define substitution explicitly | Raw `Level` ASTs on import; valuations for typing | Preserves raw `Level` trees (`Export/Basic.lean:420-429`) | Simplifies `max`/`imax` on import (`parse.rs:919-941`, `verified_level_store.rs:86-116`) | Rust stores raw `Level` ASTs on import (keeping smart constructors only where internal synthesis/substitution specifies them) |
| 12. Quotient package | Verify original safe singleton `Eq`/`Eq.refl` structurally; admit `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` in order (`Eq` → `Quot` → `Quot.mk` → `{lift, ind}`) with exact names, arities `1,1,2,1`, and canonical `eqProj` signatures typed in `E` | Submitted original `Eq`, `Eq.refl`, and `Quot*` signatures | Checks `Quot*` structurally (`Raw.lean:1665-1707,1767-1807`), but checks `Eq` only via installed `KEq.isEq` (`Check.lean:72-83`) | Checks `Eq`, `Eq.refl`, and all four `Quot*` structurally (`quotient.rs:16-188`) | Lean checks original `Eq` and `Eq.refl` signatures structurally alongside `KEq.isEq` |
| 13. Reserved builtins | Enforce the 23-name manifest (kind, safety, level arity, ctor order, exact `eqProj` signature) on both lanes; gate literal and arithmetic accelerators on separate semantic witnesses at use | Declaration name, kind, safety, and written signature | Reserves `_nested` and four `Quot*` names (`Raw.lean:129-136`); opportunistic `Nat`/`Bool`/`String` acceleration (`Raw.lean:1243-1367`) | Enforces all 23 names unconditionally (`builtins.rs:50-143,163-275`, `quotient.rs:19-93`) plus lazy `String` schema (`nbe/string_schema.rs:13-63`) | Lean enforces the 19 remaining manifest entries at declaration admission while keeping accelerator witnesses separate |

## 1. Names, safety and reservation

Take a nonempty ordered list of primary families `T_0, ..., T_{m-1}` (`m ≥ 1`), an ordered list of constructors `T_s.ctors` per family, and a duplicate-free universe parameter list `ps` shared verbatim by every family and constructor. Let `genRecNames = [T_0.rec, ..., T_{m-1}.rec, T_0.rec_1, ..., T_0.rec_N]` where `N` is the auxiliary count from §§6–7. Write `spineOf e = (h, args)` for the unique maximal application with non-application head `h` and arguments in left-to-right order.

```lean
def hasRoot (root : String) : Name → Bool
  | .str .anonymous s => s == root
  | .num .anonymous _ | .anonymous => false
  | .str p _ | .num p _ => hasRoot root p

def mentionsRoot (root : String) : Expr → Bool
  | .const n _ => hasRoot root n
  | .proj n _ s => hasRoot root n || mentionsRoot root s
  | .app f a | .lam f a | .forallE f a => mentionsRoot root f || mentionsRoot root a
  | .letE t v b => mentionsRoot root t || mentionsRoot root v || mentionsRoot root b
  | .bvar _ | .sort _ | .natLit _ | .stringLit _ => false
```

Require every family, constructor and generated recursor name to be fresh in `E` and pairwise distinct, including omitted recursors. Check the root `_nested` on all submitted declaration names and on all types, values and rule RHSs. An implementation may meet the condition on terms by an invariant instead of a scan: submitted terms are checked closed against the environment before any auxiliary is declared, and auxiliaries are removed before the block is published, so no submitted term can resolve to one. Every dependency, including a projection owner or literal-support name, must be visible and safe in its stage. Reject mixed safety; consistently unsafe blocks lie outside safe admission. Pinned Value declines on any unsafe bit (`Raw.lean:880-882,1625-1628`); Rust checks consistency (`inductive.rs:686-715,1829-1831`). Constructors may have any fresh name at ordinary declaration. On export, accept a duplicate-free subset of generated recursors closed under references in its generated signatures and RHSs. Omitted names receive no binding. The current explicit omitted-dependency tests inspect supplied RHSs (`Raw.lean:1221-1236`, `inductive.rs:1768-1799`).

**Supplies.** Freshness and stage resolution identify the intended public head. Linking that head to its actual checked prefix requires the name-table and installed-witness invariants (`RawSound.lean:176-210`, `ideas/nested-inductive-metatheory.md:230-233`).

**Real input.** Ordinary constructors may lie outside their owner's namespace: `Lean.Macro.State` (`numParams = 0`) has private constructor `_private.Init.Prelude.0.Lean.Macro.State.mk` (`kernel/pgo/init-prelude.ndjson.gz:11804`, `stock src/Init/Prelude.lean:5981-5989`), and the five large exports contain 6–160 such ordinary constructors (`stock src/kernel/inductive.cpp:456-469` imposes no global prefix rule).

## 2. Former telescope and shared parameters

Let `np` be the declared shared parameter count. Check every submitted former type `T_s.ty` (`0 ≤ s < m`) in predecessor `E` under `ps` (`infer_sort`). Define canonical annotation gadgets in `E` as safe, non-partial, 1-level-param definitions where `outParam` and `semiOutParam` have body `fun (α : Sort u) => α` and `optParam` and `autoParam` have body `fun (α : Sort u) (_ : _) => α`; `unannotated(e)` iteratively strips saturated outer head applications of verified canonical gadgets. Rust validates the definitions; stock consumes these annotations by name and arity (`inductive.rs:298-362`, `stock src/kernel/inductive.cpp:220-227`, `stock src/Lean/Expr.lean:1708-1745`).

1. First former parameters (`s = 0`): Require the first `np` binders of `T_0.ty` to be literal syntactic `Π` nodes (no reduction before peeling). For each `i < np`, verify `infer_sort(a_i)` in `E` at earlier shared locals `P[0..i-1]`, open `P[i]` with domain `unannotated(a_i)`, and substitute `P[i]` into the body.
2. Later former parameters (`s > 0`): Repeatedly reduce `T_s.ty` by typed kernel WHNF in `E` (head `β`, `ζ`, transparent checked `δ`, permitted earlier `proj`/structure reduction, and earlier recursor/quotient `ι` including certified literal computation; never unfolding opaque constants or theorems) to expose each of the first `np` `Π` binders. For each `i < np`, check `a_i` inhabits a sort at `P[0..i-1]`, require `defeq(a_i, P[i].ty)` in `E`, and substitute `P[i]`. Exact equality with the already typed domain may reuse its witness.
3. Index telescope and final sort (all `s < m`): Continue applying typed kernel WHNF in `E` after the `np` parameters, consuming each exposed `Π` as an index binder (checking `infer_sort` on its domain and opening with `unannotated`), until WHNF yields `Sort l_s` with `l_s` valid over `ps`. Require the index binder count to equal `nidx_s` and require semantic equivalence `level_eq(l_s, l_0)` (§8). Set `L := l_0`. The index domain recorded for the public generator (§10) is the domain of the exposed `Π` as it stands after opening, with outer annotation stripping. A type-equal readback of an evaluated domain is different syntax under `eqProj` (a domain `let U : Type 1 := Type; U` reads back as `Type`) and may serve only the positional check.
4. Constructor parameters. Require `np` literal Πs on each original constructor. At position `i` resolve every occurrence in its written domain in `E` at the preceding shared locals, check it inhabits a sort there, and require typed conversion in `E` to `P[i].ty` before opening the body with `P[i]`. Also type the whole constructor in `F`. Thus even a dead mention of a new family in a parameter domain fails. Copied prefixes bind the already checked `P`.

**Supplies.** The checked common telescope and the opened index telescopes provide source evidence for M1–M2. The translation must preserve their predecessor typings and the inferred result sort (`ideas/nested-inductive-metatheory.md:214-217`, `CheckSound.lean:3546-3556`).

**Real input.** Stock peels the first former’s and every constructor’s parameter prefixes literally, uses WHNF on former tails and compares domains by conversion. Stock checks constructor types with the families installed (`stock src/kernel/inductive.cpp:254-295,456-489,1138-1171`). The elaborator abstracts shared section parameters on both types and constructors and can promote an index prefix (`stock src/Lean/Elab/MutualInductive.lean:483-495,1180-1186,1205-1221,1429-1434,1473-1482`). In the five exports every shared domain had its counterpart’s expression ID except the third parameter of `CategoryTheory.Cat.FreeReflRel.mk`: `CategoryTheory.Paths #1` converts by predecessor δβ to `#1` (`mathlib.ndjson:6950517-6950518,6953330`). All those domains resolve in `E`. Stock’s direct `addDecl` fixture also accepts the predecessor conversion `IdT Type ≡ Type` (`stock tests/elab/issue_14576_nonuniform.lean:156-176`). Some former index tails require WHNF (`stock tests/elab/2500.lean:2-15`, `mathlib.ndjson:6889617`, `compstark.ndjson:17908985`). **Open:** coverage of `E` scoping for other producers, especially pre-kernel submissions with promoted indices.

## 3. Uniformity

Walk every original constructor type `c.ty` as written (no reduction, visiting parameter domains, dead `let` types/values/bodies) with bound-variable depth `d` starting at `0`, using `natLits = {Nat, Nat.zero, Nat.succ}` and `strLits = natLits ∪ {String, String.ofList, Char, Char.ofNat, List, List.nil, List.cons}` (`term.rs:57-73`).

```lean
def checkUniform (blockNames : List Name) (nlevels : Nat) (np : Nat) : Nat → Expr → Bool
  | d, e =>
    let (hd, args) := spineOf e
    match hd with
    | .const nm us =>
      if blockNames.contains nm then
        args.length ≥ np &&
        us == (List.range nlevels).map Level.param &&
        d ≥ np &&
        (List.range np).all (fun i => args[i]? == some (.bvar (d - 1 - i))) &&
        (args.drop np).all (checkUniform blockNames nlevels np d)
      else
        args.all (checkUniform blockNames nlevels np d)
    | .lam t b | .forallE t b =>
      checkUniform blockNames nlevels np d t && checkUniform blockNames nlevels np (d + 1) b &&
      args.all (checkUniform blockNames nlevels np d)
    | .letE t v b =>
      checkUniform blockNames nlevels np d t && checkUniform blockNames nlevels np d v &&
      checkUniform blockNames nlevels np (d + 1) b && args.all (checkUniform blockNames nlevels np d)
    | .proj nm _ s =>
      !blockNames.contains nm && checkUniform blockNames nlevels np d s &&
      args.all (checkUniform blockNames nlevels np d)
    | .natLit _ => !blockNames.any natLits.contains && args.all (checkUniform blockNames nlevels np d)
    | .stringLit _ => !blockNames.any strLits.contains && args.all (checkUniform blockNames nlevels np d)
    | .bvar _ | .sort _ => args.all (checkUniform blockNames nlevels np d)
```

For a hand-built `T : Type → Type`, write `mk : Π (a : (let f : Type → Type := fun b => T b; Type)), T a`. The dead `T b` passes uniformity at depth one and its domain converts to Type in `F`. Section 2 rejects it because the written domain references `T` outside `E`. Stock’s uniformity walk tests constant occurrences; the projection-owner and literal-dependency checks are project conditions (`stock src/kernel/inductive.cpp:134-164`, `inductive.rs:139-194`).

**Supplies.** The uniformity walk constrains the syntax of primary applications, even when later reduction erases them. The shared telescope and well-scoped substitution are also needed to identify their arguments with the fixed parameters in model condition 2 (`ideas/nested-inductive-consistency.md:28`).

**Real input.** Stock’s direct submission with `Ignore (D Nat)` as a field fails even though WHNF erases the offending occurrence; the elaborated `T.mk` reaches the kernel with `T p` in its ignored argument (`stock tests/elab/issue_14576_nonuniform.lean:94-113,200-210`, `stock src/kernel/inductive.cpp:134-164`).

## 4. Constructor telescope and result

Type every original constructor in `F` and every specialized temporary constructor in its private family-only world. Read the `np` literal parameter binders under §2, then open each remaining literal outer Π as a field with a fresh local of its `unannotated` domain. For a submitted constructor the number of fields must equal `c.nfields`; on export also check `c.induct` and `c.cidx`. Let `(hd,args) := spineOf cod` on the remaining written codomain.

- `hd = Const(owner, ls)` where `owner` is `c`'s declared family (primary `T_s` or temporary auxiliary `aux_a`), with `ls == (List.range ps.length).map Level.param` structurally (§11);
- `args.length == np + nidx(owner)` and `args[i] == P[i]` literally for every `i < np`;
- every target index `t_j = args[np + j]` (`j < nidx(owner)`) is syntactically free of all active families and earlier recursive fields (`!hasOcc active t_j` and `independent earlierRec t_j`), and types sequentially against `owner`'s index telescope (transported to the ordinary-field context `ordCtx` for the positional block).

Read the written result spine immediately and keep the identities of its locals. The test against recursive fields uses the classification of §5, which follows the expansion of §§6–7, so it is applied once the fields of the expanded block are classified, and to each private copy as well as to the original constructors.

**Supplies.** The typed result indices in the ordinary-field context are the source witnesses to transport to M5 and to the fixed output keys of model condition 2 (`Check.lean:469-475,554-577`, `ideas/nested-inductive-metatheory.md:222`, `ideas/nested-inductive-consistency.md:28`).

**Real input.** The indexed constructors of `MyVect` end in `MyVect α 0` and `MyVect α (n + 1)` (`stock tests/elab/print_cmd.lean:232-237`). Stock opens literal constructor Πs and checks the remaining application’s head, parameters, arity and index occurrences (`stock src/kernel/inductive.cpp:381-397,469-494`). A transparent alias hiding the constructor telescope, or a final `let` hiding the owner, fails this written-shape rule.

## 5. Field positivity and exchange

Classify the expanded fields after §§6–7 in source order. `hasOcc S e` visits the entire written tree for a constant or projection owner in `S`, or a literal whose §3 support names meet `S`. `independent xs e` excludes free occurrences of the selected locals, including in annotations. Keep `active` fixed to all expanded families during classification, and initialize `earlierRec` empty for each constructor (`inductive.rs:37-73,226-269,363-377`).

```lean
-- Start with `xs = []`, `e = origField`, the complete original field domain typed at its actual prefix (§8).
-- 1. Fast path: if `!hasOcc active e && independent earlierRec e`, classify as ORDINARY with domain `e`.
-- 2. Otherwise compute `w := fullWhnf F_temp e` (same typed WHNF as §2) and certify `defeq e w` in `F_temp`.
-- 3. If `!hasOcc active w`: require `independent earlierRec w`;
--    classify as ORDINARY with reabstracted domain `Π xs, w` (where `xs` are any binders peeled in step 4)
--    and certified conversion `defeq origField (Π xs, w)`.
-- 4. If `w = Pi dom body`: require `!hasOcc active dom && independent earlierRec dom`;
--    bind `x : unannotated(dom)`, append `x` to `xs`, and recurse from step 2 on `body[x]`.
-- 5. Otherwise require `w = H.{ls} P_0..P_{np-1} i_1..i_r` with `H ∈ active`, `ls` the positional block-level vector,
--    `r == nidx(H)`, and every `i_j` satisfying `!hasOcc active i_j && independent earlierRec i_j`.
--    Classify as RECURSIVE with telescope `xs`, target `H`, and indices `i_1..i_r`; append field local to `earlierRec`.
-- 6. Otherwise REJECT (non-positive or invalid occurrence).
```

Step 3 reabstracts all peeled binders `xs` so a field like `Π n : Nat, (let X : Type := T; Nat)` becomes `Nat → Nat` rather than losing `n`. For every claimed independent ordinary domain, recursive binder domain, recursive index, and result index, supply a well-typed thinning into `ordCtx` (agreeing with weakening back to the source context). Stably partition fields into ordinary then recursive (`metaOrder`) and supply inverse typed telescope substitutions (both composites identity, commuting with constructor application, keys, minors, and `ι`) for both primary and copied constructors. Never allocate a new nested view for a head exposed only during positivity WHNF.

**Supplies.** The thinned field and binder types and the typed recursive indices correspond to M3–M4. For M8, also identify each chosen IH with the actual restored public field by family-only typed conversion. The two typed permutations are needed to transport constructor formation and computation across field order (`ideas/nested-inductive-metatheory.md:218-229`, `ideas/nested-inductive-consistency.md:28-29,137`).

**Real input.** `arrow2.mk` takes a field `Nat → foo2` (`stock tests/elab/new_inductive2.lean:24-32`). Stock WHNFs a field mentioning the block before checking Π domains and the recursive leaf (`stock src/kernel/inductive.cpp:435-452`). The example requires higher-order classification; it does not exercise every permitted reduction. Rust certifies a reduct used for classification (`inductive.rs:226-269`); Value’s raw head reducer handles βδζ (`Raw.lean:548-581,976-1014`).

## 6. Nested-occurrence discovery

Initialize a FIFO queue with the primary families `T_0, ..., T_{m-1}` in declaration order. For each queued family, visit its constructors in declaration order, open the `np` shared literal parameters at `P`, and run the purely syntactic replacement walk `replace` on the remaining unreduced source body before any head reduction or field partition. All syntax walks use the resolved source expression after removal of nonsemantic metadata. Preserve each earlier member’s installed public source syntax for later copies, including a restored constructor of an earlier nested block.

```lean
-- At node `e` (under constructor-local binders after `P`):
-- Let `(hd, args) := spineOf e`.
-- HIT iff:
--   (1) `hd = Const(C, ls)` with earlier inductive `C`, `q := C.nparams ≤ args.length`,
--       and `ls.length == C.nlevels`;
--   (2) some `d_i := args[i]` for `i < q` contains a constant naming a primary or already allocated private family.
-- On HIT:
--   - Require all `d_i` scoped using only `P` and their own internal binders; reject a free reference to a local bound since `P`.
--   - Look up or allocate `(C, ls, args.take q)` via §7, obtaining private head `auxC`.
--   - Return `auxC.{ps} P (args.drop q)` as consecutive applications and stop. Preserve the entire suffix unchanged.
-- On MISS:
--   - Rebuild from recursively visited children in order: `App(f, a)` -> `f`, `a`; `Pi/Lam(t, b)` -> `t`, `b`;
--     `Let(t, v, b)` -> `t`, `v`, `b`; `Proj(_, _, s)` -> `s`; leaves unchanged. Only binder bodies extend scope.
```

On allocation of a sibling `J`, require the structural prefix `J` on every installed public constructor name of `J`. Instantiate `J`’s installed source former and constructor types with `ls` (§11), remove their first `q` literal Πs by capture-avoiding instantiation with `ds`, and rebind outer `P`. Retain the copied ctor’s ordinal and original public identity. Append all siblings before visiting the specialized constructor bodies. Type the copied former and its fixed index telescope, and check every restored `ds` at the earlier container’s instantiated parameter telescope in `F`, including phantom arguments. The original constructors must also type in `F` (`stock src/kernel/inductive.cpp:1057-1063,1097-1127`, `inductive.rs:2495-2537,2587-2626,2839-2850`).

**Supplies.** The public specialization and its family-only parameter typings contribute to M7. Each copied constructor provides the source fields to which M8’s IH-slot evidence must refer. Neither traversal nor the positional graph test establishes that the public presentation denotes the earlier container (`Check.lean:514-552,1061-1068`, `ideas/nested-inductive-consistency.md:28-29,135-138`). Stock checks discarded arguments later, in the restored environment (`stock src/kernel/inductive.cpp:1315-1324`).

**Real input.** Multi-round specialization on source constructors matches `stock src/kernel/inductive.cpp:1023-1180`, `stock src/kernel/replace_fn.cpp:32-70`, and `stock tests/elab/print_cmd.lean:181-198` (`Option (α × MyList α)`). Stopping at a hit without visiting trailing indices matches `stock src/kernel/inductive.cpp:1092-1096,1110-1115`, `inductive.rs:2449,2460`, and `Raw.lean:844-850`. Requiring owner-prefix constructors at a nested copy matches stock `v4.35.0`, where `name::replace_prefix` (`stock src/util/name.cpp:363-375`) leaves an out-of-namespace constructor unchanged at `stock src/kernel/inductive.cpp:1117-1125` so `m_env.check_name` (`stock src/kernel/inductive.cpp:467-469,1248-1255`, `stock src/kernel/environment.cpp:102-109`) rejects it; all 757 auxiliary rule rows across the five large exports satisfy owner-prefixing.

## 7. Auxiliary keys, numbering and finite presentation

Define an auxiliary member key as the tuple `(block_id(C), member_ord(C), ls, [d_0, ..., d_{m-1}])`, where `ls` is the ordered raw level vector (§11) and each `d_i` is the source parameter tree with outer parameters `P` abstracted over `P` in declaration order (under `h` internal binders, `P[i]` has index `h + np - 1 - i`), compared by `eqProj` structural equality (including structural raw-level equality, never semantic level equivalence and never `defeq`). Trailing index arguments are excluded from the key.

On a key miss for `(C, ls, ds)`, allocate all members `J_0, ..., J_{q-1}` of `C.all` contiguously in `C.all` order at the same `(ls, ds)` and register all `q` keys together before continuing the walk; subsequent hits reuse the registered private head. Drain allocated members in strict FIFO order. The total number of allocated members (including siblings with zero constructors or omitted recursors) is `N = numNested`, and member `a` (`0 ≤ a < N`) receives public recursor name `T_0.rec_{a+1}`.

Require finite saturated discovery and a finite positive presentation of the actual public instances: at fixed outer parameters, each state has a fixed typed index telescope. Its constructor binds independent ordinary values `o` and children `Π d : Δ(p,o), X_t(k(p,o,d))`, and returns at `k₀(p,o)`. The ordinary and branch domains and both keys are independent of varying families and child values. Include all formation fields, align each chosen IH with its child and record the correspondence to the actual earlier public specialization. The model in §8 needs this correspondence for the least auxiliary solution at each fixed candidate primary family. `checkPosGraph` checks a positional graph; the public correspondence is an additional obligation (`Check.lean:851-875,1061-1068`, `ideas/nested-inductive-consistency.md:28-29,136-138`). Both implementations report unsupported for either Rust veto. For an ordinary group (`C.numNested = 0`), test each argument `d` of `ds`: if its spine has head a member of `C.all` at any levels, and its arguments structurally equal `ds.take k` for `k < ds.length` where `k` is their count, decline. On distinct ordinary groups add `G → H` for a private family constant of `H` anywhere in a specialized constructor signature of `G`; decline on a directed cycle. These guards neither renumber views nor bound discovery (`inductive.rs:2119-2236,2815-2818`). A cap such as 256 processed views gives a resource decline (`Raw.lean:1033-1037`).

**Supplies.** The ordered key map identifies each auxiliary member with one public recursor ordinal and its motive and minor positions. Finite numbering is evidence of the presentation’s index set; positivity and interpretation of its clauses require separate witnesses (`ideas/nested-inductive-consistency.md:28-29,136-138`).

**Real input.** Stock prints distinct `MyList.rec_1` and `MyList.rec_2` for `Option` and `Prod` (`stock tests/elab/print_cmd.lean:181-230`). Its structural lookup, contiguous sibling insertion, FIFO and naming appear in `stock src/kernel/inductive.cpp:1076-1127,1155-1178,1191-1216`. The two additional Rust vetoes are exercised by `inductive.rs:3992-4002` and `kernel/tests/nested_own_prefix.rs:236-257`.

## 8. Universes, stored bodies and elimination

Write `eval ν l : Nat` for standard universe evaluation (`eval ν 0 = 0`, `eval ν (param i) = ν(i)`, `eval ν (S a) = eval ν a + 1`, `eval ν (Max a b) = max (eval ν a) (eval ν b)`, `eval ν (IMax a b) = if eval ν b = 0 then 0 else max (eval ν a) (eval ν b)`), `level_eq a b` for `∀ ν, eval ν a = eval ν b`, `level_le a b` for `∀ ν, eval ν a ≤ eval ν b`, and `is_not_zero l` for `∀ ν, eval ν l > 0` (syntactically: `false` on `0`/`param`, `true` on `S _`, disjunction on `Max`, right child on `IMax`, `stock src/kernel/level.cpp:160-172`).

1. Common result level: Require `level_eq(l_s, L)` for every primary former `T_s` and every temporary auxiliary former `aux_a` (including 0-constructor views), and require `level_eq(C.level{ls}, L)` for each restored view's instantiated container sort. Index domains are not bounded by `L`.
2. Global field-sort disjunction: For every complete constructor field domain `A_f : Sort b` of every primary and copied constructor, require `(level_eq L 0) ∨ (level_le b L)` globally (not the weaker pointwise `level_le (imax b L) L`, which holds at `L = u, b = 1` where neither global disjunct holds).
3. Homogeneous nested blocks. A common result level that vanishes at some or all valuations is admissible for `N > 0`, subject to all other source conditions.
4. Elimination universe (`only_prop`) and `K` on the expanded block: Set `only_prop := false` if `is_not_zero L`. Otherwise set `only_prop := true` iff `m + N > 1`, or `|ctors(T_0)| > 1`, or `|ctors(T_0)| == 1` and its unique constructor has a field `f` whose domain sort `b` does not satisfy `level_eq b 0` and `f` does not occur as a whole bare argument in the constructor's result application spine. When `only_prop = false` prepend the first unused name from `u,u_1,u_2,…` at level position 0; otherwise the motive sort is `Prop`. Set `isK := (m == 1 && N == 0 && level_eq L 0 && |ctors(T_0)| == 1 && c_0.nfields == 0)`.

**Supplies.** Homogeneity entails M6 for each nonempty view (`Check.lean:518-520`). At positive homogeneous instances the full-field bound constrains stored data and branching. To use M9 one must justify the chosen elimination mode and any field recovery. The consistency corollary also requires genuine predecessor interpretations, fixed typed index spaces and keys, inverse field exchange, a finite strictly positive presentation matching the installed constructors and IHs, ambient and reachable stored-body smallness, and erased membership induction at valuations with `L = 0` (`ideas/nested-inductive-metatheory.md:199-208`, `ideas/nested-inductive-consistency.md:23-31,132-138`). Missing certification is an unsupported outcome in this specification. Pinned Value instead maps failure of its `1 ≤ L` consistency guard to `.reject .shape` (`Check.lean:1154-1159,1235-1239`, `Raw.lean:1809-1813`).

**Real input.** Homogeneity on the temporary mutual members, the global field-sort disjunction `is_geq(L, b) || normalizes_to_zero(L)`, and expanded-block `elim_only_at_universe_zero`/`init_K_target` match `stock src/kernel/inductive.cpp:290-295,478-485,522-616` and `inductive.rs:966-978,998-1013,1066-1071,1224-1228,1270-1293,2542-2567`. Homogeneous nested `Prop` is already required by the typed-entry test `s0_container_erasing_a_nested_occurrence` (`kernel/tests/nested_own_prefix.rs:261-274`). Rust's extra `index_level` check (`inductive.rs:2558-2566`) is not part of the model condition and should be derived from specialization or reported separately.

## 9. Metadata and record identity

Compute both flags over all consecutive outer literal Π domains of all expanded constructors, including copied siblings, before positivity WHNF. Preserve each opened domain as written; neither flag depends on an IH telescope. Use resolved constant occurrences in the domain tree. Own projection owners and literal dependencies are checked separately in §§1 and 3.

- `isRec` holds iff one such domain contains an active family constant.
- `isReflexive` holds iff one such domain is itself a literal Π and contains an active family constant. Original parameter domains have been scoped in `E` and copied prefixes bind the same `P`. Skipping exactly those domains is an equivalent implementation once that invariant is established.
- Counts and lists: `all == [T_0, ..., T_{m-1}]` on every primary family and every recursor; `numParams == np`; `numIndices` equal to its owner’s checked index count (the specialized member’s own index count on an auxiliary recursor); `ctors` lists in declaration order with the recorded `induct` owner and zero-based `cidx`; `numFields` = literal post-parameter `Π` count; `numNested == N`; `numMotives == m + N`; `numMinors == Σ_s |T_s.ctors| + Σ_a |aux_a.ctors|`; `k == isK`; `isUnsafe` uniform.

On the export lane, every supplied family, constructor, and recursor metadata field (including per-rule `(ctor, nfields)` using the container's public constructor name on auxiliary rules) must equal its derived value. The computed `isRec` bit enters single-constructor structure eligibility (`nbe.rs:1296-1303`, `stock src/kernel/inductive.cpp:29-33`), but submitted metadata flags are claims verified against derivation, never authority for η, projections, or reduction.

**Supplies.** Verified metadata identifies the positions and arities of the public records to relate to the positional certificate. The proved raw statement records selected recursor metadata and per-rule descriptors; it does not by itself identify every derived flag with stock’s generator (`RawSound.lean:1194-1205,1398-1489`).

**Real input.** Stock scans all outer Π domains for both flags and carries the flags through restoration (`stock src/kernel/inductive.cpp:307-352,1290-1300`). Rust computes `isRec` across the prefix but tests `isReflexive` only after the constructor-parameter branch (`inductive.rs:1076-1091,1206-1223,1236-1238`). An alias `Fn X := Nat → X` can expose a Π to positivity while contributing no literal Π to `isReflexive`.

## 10. Recursor types, restoration and oriented rules

Generate the full package on the temporary block in member order `j = 0, …, m+N−1`. If `only_prop`, the motive level is `e=0` and `recLvls=ps`. Otherwise introduce fresh `elim` before `ps`, set `e=elim`, and embed all original block levels by the corresponding shift in parameter positions. Use the §2 binders for `P` and the opened index telescopes. In the public field binders below use the original expanded, outer-annotation-stripped field domains in source order, including any independent domain that §5 later converts for the positional presentation (`stock src/kernel/inductive.cpp:632-681,719-746,752-767`).

- Motives: For each member `j` with index telescope `i` (opened with `unannotated`) and major `z : I_j.{ps} P i`, bind motive `M_j : Π i (z : I_j.{ps} P i), Sort e`.
- Minors: For each member `j` and each constructor `c` of `j` (in member then constructor order), let `f = [f_0, ..., f_{k-1}]` be `c`'s fields in source order (`unannotated` domains) and `f_{h_1}, ..., f_{h_r}` its recursive fields in relative order. Each recursive field `f_{h_q}` with certified reduced type `Π x : Δ_q, I_{t_q}.{ps} P k_q(x)` contributes induction hypothesis `IH_q : Π x : Δ_q, M_{t_q} k_q(x) (f_{h_q} x)`. Bind minor `m_{j,c} : Π f IH_1 ... IH_r, M_j resultIndices (c.{ps} P f)`.
- Recursor type: For member `j`, `genRecTy[j] := Π P M_0..M_{m+N-1} m_0..m_{nmin-1} i (z : I_j.{ps} P i), M_j i z`.
- Oriented rule RHS: For member `j` and constructor `c` of `j` (global minor index `mi`), `genRhs[j,c] := λ P M m f, m_{mi} f (λ x : Δ_1, r_{t_1}.{recLvls} P M m k_1(x) (f_{h_1} x)) ... (λ x : Δ_r, r_{t_r}.{recLvls} P M m k_r(x) (f_{h_r} x))` (with zero-binder telescopes emitting direct applications, and no extra `λ` for indices or major).
- Restoration. For a type open its leading `np` Πs, and for a rule open its leading `np` λs. Traverse the remaining term capture-avoiding. Rename a private recursor to its numbered public name, retaining its level vector. For a private family or constructor with application spine `args`, require `args.length ≥ np`; split at exactly `np` into `A` and `tail`. In its saved public template `C.{ls} ds` or `origCtor.{ls} ds`, substitute the restored actuals `A` simultaneously for the fixed `P`, then apply the restored `tail` in order. Traverse children on a miss and reabstract the outer locals. Restore rule labels by actual constructor owner and ordinal. Apply restoration also to expanded primary constructor types. Require private names absent from all installed syntax and a checked correspondence of those public types with the original submissions. Rust instantiates at the occurrence and restores the suffix (`inductive.rs:2628-2698`). Stock instantiates at the opened outer locals and keeps the suffix on a hit (`stock src/kernel/inductive.cpp:927-974,1265-1287`). **Open:** prove the two give the same projected output on generated packages, including the canonical parameter spine and suffix at every hit.

Check every restored signature in `C`. For each constructor form the symbolic redex with the canonical parameters, motives, minors, result indices and constructor major. In `R₀` infer its type and check the generated RHS applied to the corresponding parameters, motives, minors and fields at that type, without reducing this redex by a new rule. Prove the installed ι step agrees with that RHS under the inverse field exchanges. For each supplied record validate scope and metadata, then compare its type and each ordered RHS to the restored generated terms by `eqProj`. Identify level binder names by their positions without rebuilding level trees. Install the generated rules. The Rust fix compares term constructors structurally but uses node equality at leaves, including level handles on sorts/constants (`0c199e4aac:kernel/src/inductive.rs:110-135,1881-1914`).

**Supplies.** Matching oriented rule syntax ties a supplied record to a generated operation. The generator must still establish dependent ι typing and the public computation equation (`ideas/nested-inductive-consistency.md:28-29,137`). With ι disabled, proof irrelevance still equates the `Or.rec` self-redex `Or.rec M l r (Or.inl a)` with `l a` at the same proposition (`stock src/Init/Prelude.lean:667-671`, `stock src/kernel/inductive.cpp:522-539`, `stock src/kernel/type_checker.cpp:899-906`).

**Real input.** The default upstream exporter reads installed `.recInfo` and serializes its type and each `rule.rhs` (`upstream Export.lean:35-42,130-153,229-233,333-348,375-387,405-410`). `Nat.rec` appears in `kernel/pgo/init-prelude.ndjson.gz:51`; a nested recursor with recursive calls to a numbered auxiliary appears in `stock tests/elab/print_cmd.lean:181-198`. These identify the producer’s terms, without establishing agreement with an independent generator.

## 11. Level representation and substitution

```lean
inductive Level where
  | zero | param (idx : Nat) | succ (l : Level) | max (a b : Level) | imax (a b : Level)
  deriving BEq   -- exact ordered structural tree equality
```

Both lanes import raw `Level` trees verbatim with zero import-time rewriting or fixed-point rejection; validate every referenced index and parameter scope before any projection. Use exact structural `BEq` on raw `Level` trees in uniformity (§3), constructor returns (§4), auxiliary keys (§7), generated recursor/rule comparison (§10), and canonical quotient/builtin signatures (§§12–13). Use semantic `level_eq` and `level_le` (§8) exclusively in typing and universe checks.

For specialization define simultaneous `instLevel σ` from the complete source level context to the target context. `0` stays `0`; `param i` returns `σ[i]` verbatim. Recurse on the children of `succ`, `max` and `imax`. If all substituted children are structurally unchanged, retain the original node. Otherwise build `succ a'`, `mkMax a' b'` or `mkIMax a' b'`, respectively. Apply this traversal to every `Sort` and constant level vector when specializing a term. Positional renaming of a record in §10 uses the existing positional trees. The smart-constructor clauses are from `stock src/kernel/level.cpp:66-103,112-123`; stock’s changed-path test is at `stock src/kernel/level.cpp:301-339`.

- `mkMax a b`: if `a == b` return `a`; if `a == 0` return `b`; if `b == 0` return `a`; if `b = max a _` or `max _ a` return `b` (and symmetrically for `a`); strip leading `succ`s into `(base, offset)` and if bases are structurally equal return the operand with larger offset (covering explicit numerals); else `max a b`.
- `mkIMax a b`: if `is_not_zero b` return `mkMax a b`; if `b == 0` return `0`; if `a == 0` or `a == succ 0` return `b`; if `a == b` return `a`; else `imax a b`.

**Open:** show that stock’s pointer-identity unchanged-child tests and the structural test give the same producer keys and restored terms on supported submissions. A freshly allocated but structurally identical child of a nonfixed `max` can distinguish the tests. Compare key partitions and complete operation syntax before and after export, including `MData`/`let.nonDep` erasure (`stock src/kernel/level.cpp:301-339`, `stock src/kernel/expr_eq_fn.cpp:72-84,98-110`).

**Supplies.** Structural decoding identifies source spellings. Semantic substitution requires `eval ν (instLevel σ l) = eval (fun i => eval ν σ[i]) l`, using the valuation identities of `mkMax` and `mkIMax`. This lemma does not imply preservation of structural keys (`stock src/kernel/level.cpp:81-123`, `Export/Basic.lean:420-429`).

**Real input.** `aeneas.ndjson:7190849` contains `IMax(1, param)` and `comppoly.ndjson:6758829` contains `Max(0, param)`. Stock’s Lean-level constructors permit these trees (`stock src/Lean/Level.lean:90-106,142-161`). The stored records do not identify which producer call built them. Operand order also occurs in `stock tests/elab/issue4650.lean:3-19`.

## 12. The quotient package

Admit the four quotient primitives sequentially with exact name, `QuotientKind`, freshness in `E`, duplicate-free universe binders of arities (`1, 1, 2, 1`), prerequisite chain `Eq` → `Quot` → `Quot.mk` → `{Quot.lift, Quot.ind}`, `eqProj` structural signature equality, and sort typing in `E`:

```lean
-- Prerequisite `Eq` (checked as original safe singleton 1-level 2-param 1-index 0-nested inductive in E):
--   Eq.{u}       : ∀ (α : Sort u), α → α → Prop
--   Eq.refl.{u}  : ∀ (α : Sort u) (a : α), Eq.{u} α a a
-- Four quotient primitives (writing Q := Quot.{u} α r, mk a := Quot.mk.{u} α r a):
--   Quot.{u}        [type] : ∀ (α : Sort u) (r : α → α → Prop), Sort u
--   Quot.mk.{u}     [ctor] : ∀ (α : Sort u) (r : α → α → Prop) (a : α), Q
--   Quot.lift.{u,v} [lift] : ∀ (α : Sort u) (r : α → α → Prop) (β : Sort v) (f : α → β),
--                              (∀ a b : α, r a b → Eq.{v} β (f a) (f b)) → Q → β
--   Quot.ind.{u}    [ind]  : ∀ (α : Sort u) (r : α → α → Prop) (β : Q → Prop),
--                              (∀ a : α, β (mk a)) → ∀ q : Q, β q
```

Capture the verified `Eq` and `Quot` package identity at `Quot`, require `Quot` before `Quot.mk`, and require the same package's `Quot` and `Quot.mk` before either `Quot.lift` or `Quot.ind` (even though `Quot.lift`'s type does not mention `Quot.mk`). No user-supplied reduction rules exist; primitive reductions compute `Quot.lift ... f h (Quot.mk ... a) ≡ f a` and `Quot.ind ... h (Quot.mk ... a) ≡ h a`. The reductions retain any extra application arguments (`stock src/kernel/quot.h:39-69`).

**Supplies.** The original Eq package is the source object to identify with the denoting positional `Eq.block`; `KEq.isEq_sound` requires denotation as well as a successful positional test. A quotient model additionally needs the native interpretation of that actual predecessor. Component prerequisites and term typing appear in the raw certificate (`Check.lean:72-97`, `RawSound.lean:1370-1397`, `ideas/nested-inductive-consistency.md:27`).

**Real input.** Stock `v4.35.0` validates `Eq` and its sole constructor structurally (`stock src/kernel/quot.cpp:19-47`, looking up the constructor from `Eq`'s constructor list) and installs all four `Quot*` operations together (`stock src/kernel/quot.cpp:47-103`); the Leap typed and export interfaces accept component declarations subject to the prerequisite order (`declaration.rs:120-123,283-288`, `quotient.rs:16-188`, `Raw.lean:1665-1707,1767-1807`).

## 13. Reserved builtin packages

Enforce the full 23-name manifest of `builtins.rs:62-275` on every candidate declaration across both lanes (exact declaration kind, safety, universe arity, constructor names/order, and `eqProj` structural signature):

- Quotients (4 names): `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` (§12).
- Singleton inductives and constructors (15 names, universe-monomorphic except `Eq` and `Nonempty`): `False : Prop` (0 ctors); `True : Prop` (`True.intro : True`); `Eq.{u}` and `Eq.refl.{u}` (§12); `Nat : Type` (`Nat.zero : Nat`, `Nat.succ : Nat → Nat`); `Bool : Type` (`Bool.false : Bool`, `Bool.true : Bool`); `Nonempty.{u} (α : Sort u) : Prop` (`Nonempty.intro : ∀ α, α → Nonempty.{u} α`, 1 param, 0 indices); `Iff (a b : Prop) : Prop` (`Iff.intro : ∀ a b, (a → b) → (b → a) → Iff a b`, 2 params, 0 indices).
- Axioms (4 names): `propext : ∀ a b : Prop, Iff a b → Eq.{1} Prop a b`; `Classical.choice.{u} : ∀ α : Sort u, Nonempty.{u} α → α`; `Quot.sound.{u} : ∀ (α : Sort u) (r : α → α → Prop) (a b : α), r a b → Eq.{u} (Quot.{u} α r) (Quot.mk.{u} α r a) (Quot.mk.{u} α r b)`; `Lean.trustCompiler : True`.

The quotient primitive needs genuine identities for the earlier equality package and its own components. Nat literals and native arithmetic require the Nat constructor schema and evidence for each enabled operation. Boolean-valued comparisons also require Bool and its constructor order. String literals require the ten §3 bindings and the supported `String.ofList` body (`nbe/string_schema.rs:13-83`, `Raw.lean:1243-1367`, `RawSound.lean:229-259`). The remaining eleven names fix the public prelude and the signatures reported by an axiom-name audit. Axioms still require interpretations or explicit hypotheses.

**Supplies.** Manifest checks protect the declared identities and types. Acceleration validity and correspondence between active slots and named bindings remain separate premises or invariants (`CheckSound.lean:3548-3556`, `RawSound.lean:229-259,2112-2126`).

**Real input.** Stock’s negative fixture installs an axiom named `Quot.lift` and fails later during quotient initialization (`stock tests/elab_fail/kernelQuotNameCollision.lean:16-25`, `stock src/kernel/quot.cpp:47-56`). Unconditional declaration-time reservation is project policy (`builtins.rs:50-84,163-184`).

## Typed entry and export lane

The typed interface supplies ordered family and constructor signatures, `params`, `indices`, `fields`, and safety bits; `Declaration::Quotient` supplies a kind and signature. Validate handle bounds, scope, visibility, counts, and all formation rules. Generate and publish every inductive operation, deriving ownership, ordinal and metadata. Resolve an identity containing the reserved `_leap_copy` component only if minted or resolved by the current module view. Only the export lane compares supplied recursors. Identical replay and minted `_leap_copy` identities are separate incremental-entry operations (`declaration.rs:61-86,95-123,195-245,279-288`, `parse/views.rs:678-703`).

The export decoder must enforce each required field exactly once, permit only fields of the declared format version, check integer bounds and require unique IDs per table throughout the stream. Name and level ID 0 are predefined; expression ID 0 is available. Resolve typed backward references. Require the flat constructor records to be a bijection with the ordered family constructor lists; their physical order does not determine logical order. Check redundant metadata and the supplied closed recursor subset. This is a decoder contract: Rust rejects duplicate universe IDs and checks inductive field sets, whereas Value’s table insertion can overwrite and its named-field parsers select required fields (`parse.rs:322-324,904-947`, `inductive.rs:576-633,642-660`, `Export/Basic.lean:345-363,482-525,733-754`). Prove agreement of both lanes on the generated package restricted to visible names; decoding and ordered IO delivery require separate refinements (`RawSound.lean:2367-2439`, `Export/Driver.lean:163-187`).

## Measurements and acceptance experiment

Static reads of five existing `lean4export 3.1.0` streams. Each row counts its own file, and the files share declarations (`aeneas.ndjson:1`, `comppoly.ndjson:1`, `compstark.ndjson:1`, `init.ndjson:1`, `mathlib.ndjson:1`). `Mutual primary` counts multi-primary blocks; `Aux recs / aux rows` counts supplied auxiliary recursor records and their rule rows. `Outside` counts primary constructor names lacking their actual owner prefix. `Nonfixed` counts Max/IMax records changed by bottom-up smart reconstruction, including changes below the root. `Hidden index tail` counts formers with fewer literal leading Πs than `np + numIndices`. Producer versions and paths are in Builds on.

| Export | Blocks | Mutual primary | Nested blocks | Aux recs / aux rows | Outside | Max / IMax | Nonfixed | Supplied RHSs | Hidden index tail |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Aeneas | 4,030 | 13 | 46 | 141 / 214 | 160 | 2,593 / 532 | 2 | 6,435 | 0 |
| CompPoly | 4,048 | 13 | 42 | 127 / 187 | 114 | 9,248 / 784 | 12 | 6,086 | 0 |
| CompStark | 4,809 | 14 | 42 | 127 / 187 | 114 | 18,335 / 1,667 | 12 | 7,055 | 8 |
| Arena Init | 615 | 0 | 1 | 2 / 3 | 6 | 270 / 150 | 0 | 842 | 0 |
| Arena Mathlib | 6,798 | 14 | 38 | 112 / 166 | 95 | 35,316 / 3,229 | 26 | 9,727 | 31 |

The 757 auxiliary rule rows all have their actual owner prefix; each expected auxiliary recursor was present and nonempty. No nonfixed level was syntactically reachable from an original former, constructor, supplied recursor type or RHS in these files. All sampled constructor parameter domains fit §2, and all nested former results were directly positive. Every RHS had `np + numMotives + numMinors + nfields` leading λs and a body headed by a variable in the minor range. These observations leave full type/RHS agreement, correct minor selection and field order, pre-export key fidelity and possibly-zero nested behavior unmeasured.

Pin stock, exporter and both implementations. Capture matching pre-kernel submissions and installed public records (`stock src/Lean/Elab/MutualInductive.lean:1429-1434`, `stock src/kernel/inductive.cpp:1265-1314`). Exercise `Init`, `Std`, `Lean`, full Mathlib, Arena, Aeneas, CompPoly, CompStark, stock successful and expected-error tests, and typed-only regressions. Compare Rust typed and export entry, Lean decoded checking and byte delivery. Record denominators by producer, lane and safe/unsafe status; count accepts, source rejections, both decline classes, timeouts and internal errors. On each difference retain the first term, step and stage. Compare constructor parameter scope, key partitions after specialization/erasure, flags, index telescopes, both field orders, complete restored types/RHSs, and every symbolic ι step. Exercise omitted names, the proof-irrelevant self-redex, malformed records, the two guard declines and the typed nested-Prop success. Require expected outcomes for negative controls, zero unexplained losses on supported stock-safe inputs and equal public packages on equal common input. Track recorded deviations by suite (`kernel/REPORT.md:77-89`, `bench/lean-tests/deviations.tsv:7-8,16`, `kernel/tests/deviations.tsv:1-8`). A corpus result measures coverage; universal producer compatibility needs a refinement theorem.
