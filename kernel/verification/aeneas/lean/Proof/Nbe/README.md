# The evaluator proof interface

The evaluator proof relates the generated `nbe.Engine` functions to cache-free judgments on immutable codes. Bridge theorems prove each generated function meets its contract; semantic theorems prove the judgments sound in con-leche's set model.

## Interface files

- `Code.lean`: codes `CVal`/`CHead`/`CElim`/`CEnv`, the logical content of store values without memo fields or value identities. Rigid variables (binder level and type) and stored locals are separate heads; constants carry the class they were evaluated with.
- `Reads.lean`: `Reads`, how store data reads as codes; `StoreExtends`, append-only store growth.
- `Judgments.lean`: the declaration world `World`, the checking frame `Ctx`, freshness of codes, and the judgment family `Derives W Δ : Form → Prop`.
- `Realize.lean`: the semantic model interface: `ValDenotes`, `TypeRealizes` (constructor-directed type views), capture certificates.
- `Cache.lean`: scoping of codes, world extension, and `CacheOK`, the replayable evidence every store cache and memo holds.
- `Contracts.lean`: the invariant `Inv`, the contract of every function of the 116-function fixed-point block, and `CoreSpec`, their conjunction.
- `SemanticSpec.lean`: the semantic theorems of the judgments, stated and not proved.

The supporting files (`Support`, `LocalContext`, `Rename`, `ClassGate`, `Bridge`, `Extend`, `Lookup`, `Bodies`) prove properties of these definitions; `Rebuild` provides the tactics that rebuild a derivation rule by rule.

## The world

`World` holds the frozen term storage and term universe levels. Its declaration lookup is the environment's own: each `DeclInfo` carries the declaration's `env.Kind`, with definition bodies and hints, inductive parameter, index and constructor lists, constructor field counts, recursor counts, rules, K flag and parent, and quotient kinds. It also holds the engine's known constants, the native operation a constant's name identifies, and the abstract native gate `authorized`. `WorldMatches` ties a world to an engine: the declaration lookup reads `Spec.lookupDecl` with `Spec.InstallerInvariant`, and `authorized` holds wherever `native::authorized` returns true. A constant's current class is computed from its declaration. A recorded class need only fit the world (`ClassFits`: the current class, or `Opaque`), so stale opaque values replay after their constant is declared. Reductions fire only on `ClassIs`, the current non-opaque class (`ClassGate.lean`).

## The judgments

One mutual family of successful computations. Each rule is one branch of the kernel that returns a result, with the checks that branch performs before returning; failing branches have no rule.

- Evaluation: `eval σ e v`, `apply f a r`, `applyElims`, `project`; string literal construction (`strList`, `strCtor`) and typing (`stringType`); `asNat`, reading a numeral after reduction.
- Weak head reduction: `whnf` is the reflexive-transitive closure of `step`. A step is let-local unfolding, native arithmetic, delta, iota or quotient reduction. Iota decomposes into `iotaK` (K-like constructor), `iotaEta` (structure eta of the major), `iotaLit` (literal to constructor) and `iotaCheck` (the inhabitation check for families that may be propositions), with `kCtor`, `structEta`, `etaProp`, `etaFields`, `proofOnly`, `fieldsProofs`, `instMany`, `majorPremise`, `sameFamily` and `convArgs`. Quotients use `quotCheck`.
- Conversion: `conv` covers identical values, equal closures, string literals, lambdas (`lamBodies`: full body types compared below the innermost lambdas), Π, numerals, equal heads with `spines` (proof and absent arguments skipped via `sigArg`/`teleArg` and `AbsentArg`), reduction steps on either side, congruence (`cong`, `congElims`), proof irrelevance through `value_type` and the proposition test, eta, literal expansion, structure eta (`etaConv`, `etaConvFields`) and unit types.
- Typing: `infer g`, `vtype g` (infer-only `value_type` or full `checked_type`), `inst` (Π instantiation, or the suspended body inference of a lambda's type under the actual argument), `spine`, `headTy`, `constType`, `dom` (binder domains), `level` (`type_level`), `isProp`, `projType` with `projProp`, `projFields`, `propGuard`.

A binder introduces a rigid variable at any level fresh for the values it meets, so derivations do not depend on binder depth. They are equivariant under injective renamings (`Derives.rename`), and fresh choices are interchangeable (`InferD.alpha`). Derivations persist into later worlds (`WorldExtends.derives`) and into frames with more locals (`Derives.locals_mono`). Every judgment except full-grade typing holds at any universe parameters and checking scope (`Derives.unscoped`). This is because evaluation, reduction and conversion results are memoised across scopes: their internal full checks (iota and quotient inhabitation, lambda and eta body types) may come from any scope.

The family relaxes the kernel in three ways that do not affect meaning and are needed for memo replay: `whnf` may stop early; native arithmetic omits the kernel's closed-argument gate, which bounds cost; and a signature's proof-argument bit needs only the telescope up to that argument.

## Invariant and contracts

`Inv W G Δ names en` is the frame (`FrameMatches`), the world (`WorldMatches`), the store facts outside caches (`StoreInv`) and `CacheOK` for the ghost state `G` (issued scopes and insertion-time local-context origins). A contract says that a call returning `out` from an engine satisfying `Inv`, on Rust error as on success, re-establishes `Inv` in a grown frame with an extended ghost and grows the store append-only (`EnginePost`); a returned value reads as a code scoped by the inputs and related to them by the function's judgment. Contracts are stated per function in namespace `Contract`, `True` where nothing is promised yet; `CoreSpec W names fs` is their conjunction and is admissible (`coreSpec_admissible`).

## Ownership

The definitions in the interface files are shared: a package adds theorem files and proves body cases. It changes a shared definition only as a design decision, reported with its reason. A body-case package proves `Contract.f W names (Proof.Core.body fs)` for its functions under `ih : CoreSpec W names fs`, refining a `True` contract into a real one when its callers need it.

## Remaining body-case packages

Proved: `eval`, `lam_domain`, and the lambda-type case of `instantiate` (`Bodies.lean`).

- Evaluation: `eval_leaf`, `local`, `eval_memo` and its two closures, `eval_compound`, `eval_let`, `eval_let_loop`, `eval_app`, `eval_app_loop`, `eval_lam_args`, `eval_lam_args_loop`, `apply`, `apply_many`, `apply_many_loop`, `apply_elims`, `apply_elims_loop`, `project`, `string_constructor`, `string_list`, `string_list_loop`.
- Reduction: `whnf`, `whnf_loop`, `step` and its closure, `unfold`, `definition`, `native_arithmetic`, `as_nat`, `as_nat_loop`, `iota`, `k_constructor`, `structure_eta`, `structure_eta_loop`, `proof_only_structure`, `proof_only_structure_loop`, `fields_are_proofs` and its closure, `major_premise`, `major_premise_loop`, `same_family_instance`, `same_family_instance_loop`, `quot`.
- Conversion: `conv_types`, `conv`, `conv_loop0` and the closure of `conv`, `conv_step`, `conv_cold`, `conv_unit`, `conv_delta`, `conv_spines`, `conv_spines_loop1`, `probe_spines`, `probe_spines_loop1`, `congruent`, `congruent_step`, `congruent_step_loop`, the closure of `congruent_step` and `under01Boolcongruent_stepclosure`, `conv_pis` and its closure, `conv_lambdas` and its closure, `body_type`, `conv_eta` and its closure, `conv_structure_eta`, `conv_structure_eta_loop`, `proof_irrelevant`, `static_proof`, `signature`, `declared_signature`, `telescope_signature` and its closure.
- Typing: `infer` and its closure, `infer_compound`, its two closures and `infer_compound_loop`, `check_argument`, `value_type` and its closure, `checked_type` and its four closures, `checked_head_type`, `head_type`, `const_type`, `spine_type`, `spine_type_loop`, `instantiate` (Π case), `pi_apply`, `ty_pi`, `ty_value`, `pi_domain`, `type_level` and its two closures, `sort_level`, `is_prop_type` and its two closures, `projection_type`, `projection_type_loop0`, `projection_type_loop0_loop0`, `string_type`.
- Read-back: `quote`, its two closures and the loop of its first closure; their contracts stay `True` unless a client needs one.

Cross-cutting obligations: the cache reachability invariant, under which an input's memo origins allow the current frame (the precondition of `DomainContract`); establishing `WorldMatches` at engine creation (installer and native packages); and the theorems of `SemanticSpec.lean`.
