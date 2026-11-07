# The evaluator proof interface

The evaluator proof relates the generated `nbe.Engine` functions to cache-free judgments on immutable codes. Bridge theorems prove each generated function meets its contract; semantic theorems prove the judgments sound in con-leche's set model.

## Interface files

- `Code.lean`: codes `CVal`/`CHead`/`CElim`/`CEnv`, the logical content of store values without memo fields or value identities. Rigid variables (binder level and type) and stored locals are separate heads; constants carry the class they were evaluated with.
- `Reads.lean`: `Reads`, how store data reads as codes; `StoreExtends`, append-only store growth.
- `Judgments.lean`: the declaration world `World`, the checking frame `Ctx`, freshness of codes, and the judgment family `Derives W Δ : Form → Prop`.
- `SemanticReading.lean`: the exact reading of stored terms. A `Reading` is the stored terms and environment, con-leche's environment image, the constant valuation `cval : Name → (Name → Nat) → V` and the explicit locals' types; `TermDen` is con-leche's `Denotes` of the `Spec.ExprReads` image, extended to free locals by `OpenDenotes`; `ReadingMatches` ties a reading to a world.
- `Realize.lean`: the semantic model interface: the grading `TermWD` (con-leche's `WellDenoted`) of the term reading, `ValDenotes`, `TypeRealizes` (constructor-directed type views), `ValGraded` (structural grading of codes), capture certificates, `HeadSat`/`LeafSat` (rigid and local leaf satisfaction), and rescope invariance.
- `Cache.lean`: scoping of codes, world extension, local origins, the ghost state (`Ghost`: issued scopes, the local table of each context, handle origins), and `CacheOK`, the replayable evidence every store cache and memo holds.
- `Use.lean`: usable handles: `HandlesOK` (handle origins coherent with the store), `termOrigin`, `AtOrigin`.
- `Contracts.lean`: the invariant `Inv`, the contract of every function of the 116-function fixed-point block, and `CoreSpec`, their conjunction.
- `Phases.lean`: world phases and reset boundaries.
- `SemanticSpec.lean`: the semantic theorems of the judgments, stated and not proved; `SemanticCases.lean` proves their acceptance cases.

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

## Local origins and usable handles

A local origin is `independent` or `dependent c` for a local context identity `c`. The ghost local table records the locals each context has created; a frame is current when its locals are exactly its context's (the engine's frames are, as the store creates locals lazily and a context's locals only grow). Evidence (`Evidence`, `ScopedEvidence`, `InferEvidence`) holds in every current frame its origin allows, at every depth; it persists as the table grows (`Evidence.grow`). Every store handle (value, environment, spine) has a ghost origin it keeps for its lifetime; `HandlesOK` makes a handle's parts exist and have origins refining its own, and makes closures over terms with locals dependent. A handle is usable in a frame its origin allows. Cache entries and memos have the origin of the handles they are keyed by, and their results are usable wherever the key is.

## Invariant and contracts

`Inv W G Δ names en` is the frame (`FrameMatches`), current for `G`'s local table and with its scope issued at its parameters, the world (`WorldMatches`), the store facts outside caches (`StoreInv`), `CacheOK` and `HandlesOK`. A contract takes usable inputs and says that a call returning `out` from an engine satisfying `Inv`, on Rust error as on success, re-establishes `Inv` in a grown frame with an extended ghost in which every existing handle keeps its origin, and grows the store append-only (`EnginePost`); a returned value reads as a code scoped by the inputs, is usable wherever the inputs' origin `o` is, and is related to the inputs by the function's judgment in every current frame `o` allows at the call's scope (`ValOut`), which is exactly what a caller needs to record it as evidence for its key. The origin of a term's evaluation or inference is its environment's joined with the frame's context when the term has a local (`Ghost.termOrigin`). Usability is preserved on success and error because handles keep their origins; the root environment is independent, so engine entry points, which evaluate under it, start with usable inputs (`HandlesOK.root_usable`). Contracts are stated per function in namespace `Contract`, `True` where nothing is promised yet; `CoreSpec W names fs` is their conjunction and is admissible (`coreSpec_admissible`).

## Cache coverage

Every field of `nbe::Store` and every memo field, with what a reader returns from it and its evidence in `CacheOK` (or elsewhere):

- `types`, `infer`, `eval`, `checked`, `props`, `const_types`, `unfolded`, `rules`: typing, evaluation, proposition and constant derivations (as before), now with result usability.
- `vals` memos `dom`, `whnf`, `red`: domain, normal-form and step derivations at the slot's origin, results usable where the slot is.
- `equal[i]`: conversion derivations at the join of the pair's origins. `unequal`, `incongruent`: readers only refuse; no evidence.
- `consts` (`eval_leaf` returns hits for sorts and constants): the leaf's evaluation under every environment with the keyed substitution; independent closed result.
- `literals`: the literal's evaluation under every environment.
- `const_infer`: the constant's type at the substituted levels, the stored levels, and infer evidence by stamp (the reader re-checks the constant in a new scope).
- `string_types`: full string-literal typing in the recorded scope, for every fitting class of `String` (the reader returns a fresh `named(String)`).
- `level_eqs`: `LevelEqCacheWF` (true entries equal at every valuation; false entries only refuse).
- `scopes`: issued scope identities read as the ghost's parameters (`Engine::new`); `Inv.scope` ties the frame's scope to them.
- `native`, `signatures`: the native gate, proof-argument bits and absent-argument bits (`static_proof`'s `known`/`proofs` bits only refuse).
- Interning tables, read as representations: `sorts`, `nat_ids`, `vars`, `heads`, `apps`, `proj_apps`, `extended` (with `ExtendedOK` in `StoreInv`), `frame_ids`, environment `pruned` memos (agreement on the mask's cells), `subst_ids`, `subst_levels`, `subst_lists`, `imported`, `const_lists`, `list_ids`, `local_ids` (current-context entries in `FrameMatches.created`, every entry's origin is its context).
- Representation data read through `Reads`: `u`, `vals`, `spines` (their `len`/`projections` metadata is a representation fact still to state in `StoreInv` for `spine_len`/`has_projections`), `envs` (`presence` needs none: returning the environment itself is always sound), `frames`, `frame_values`, `lists`, `nats`, `substs`, `locals`, `context`.

## World phases

`Phases.lean`: within a phase the world grows and evidence replays. Temporary installation, replacement and rollback start a new phase whose world need not extend the old one; evidence crosses only a reset boundary, where the caches are empty (`CachesEmpty`) and only the native gate and signatures survive (`SurvivorsOK`, carried by `ClearCarries`). `CacheOK.of_reset` is the local reset theorem. Stated for the installer packages: `DefaultStoreSpec`, `StoreClearSpec`; proved from them: `generateNested_reset` (after `generate_nested` restores `decls` and assigns `Store::default()`) and `clear_then_rewind` (the declaration loop rewinds scratch terms right after `clear`, when no entry mentions a scratch identity). Store entries keyed by non-frozen terms (`literals`, `string_types`, `local_ids`, closures' terms) are why a rewind is a phase change.

## Semantic interface

A stored term means what con-leche's `Denotes` assigns its `Spec.ExprReads` image under the reading's `cval` and environment image (`TermDen`): constants through `env.find?` at `Level.substFn`'s assignment (undeclared and wrong-arity constants denote nothing), projections through `env.findProj?` and `field (i+1)`, literals through `natLitToConstructor`/`strLitToConstructor`. `readingAgrees` is the identity with `Denotes` on terms without locals. `Denotes` has no free-variable rule: `OpenDenotes` adds one, and is `Denotes` of the term closed over its telescope (`openDenotes_iff_close`, `termDen_iff_close`; `Reading.TeleSat` is the telescope's satisfaction), agreeing with `Denotes` on closed terms (`openDenotes_iff_denotes`). Codes read constants, projections and numerals the same way (`Reading.ConstDen`, `ProjAt`, `NatDen`), a string literal as its term. `ReadingMatches` requires the world's nodes to be the stored nodes, its levels the stored levels' evaluations, its declarations constants of the image with their universe parameters, and the engine's known constants to have their pinned names. `SemWorld` carries `ReadingMatches` and the declaration laws with the premises the checks establish: constant typing, delta, native operations at any universe arguments of matching arity, recursors under `RecFires` (family membership at the recursor's parameters, levels and indices; constructor, level and parameter pins for non-K; fieldless rules for K), quotients under representative membership and universe pins, constructor projections by arity, structure eta. The theorems take frame and leaf satisfaction (`FrameSat`, `LeafSat`: every rigid and local head lies in every view its type realizes) and structural grading; `WhnfSound` and `ConvSound` are con-leche's `RedSem`/`DefEqSem` motives without typing premises; `InstSound` concludes semantic equality of views' meanings under `InstCompatible` (checked, domain-compatible arguments; for a lambda's type, a checked closure), with directional refinement `InstRefines` separate; `RealizeFull` states full-grade realization existence; `RealizesDenote`, `FreshInvariant` and `BinderSat` are the lemmas the soundness package proves first.

Proved acceptance cases (`SemanticCases.lean`): the rigid-head case of `VTypeSound` at both grades, and for `∀ A : Type, A` instantiated at a Π type, that the previous conclusion (`Equivalent` views) fails while the restated meaning equality holds under every reading of the world, which has readings (`reads`). The general ordinary-Π case of `InstSound` rests on `EvalSound`, `RealizesDenote` and the binder lemmas.

`SemanticObstruction.lean` refutes `EvalSound W M .io`: with locals `t : Prop` and `T : t → Type`, the well-denoted, infer-only-typed term `T ((λ h : t, h) Prop)` denotes `univ 0`, not the point, and evaluates to the ungraded neutral `T Prop`. Con-leche's grading constrains nothing at an application of the proof point, and its reduction keeps the argument term, whose reading is the point; evaluation binds the argument's value instead.

## Decisions

- Local origins are context identities, and evidence quantifies over current frames of the ghost local table. Snapshot origins (a context and its locals at creation) cannot certify memos of a closure whose term's locals the store creates later, on evaluation; a context's locals are fixed once created, so every current frame of the context agrees on them.
- Memo and cache origins are the origins of the handles they are keyed by, not of the frame that wrote them, so that independent values replay across contexts; writers therefore need evidence at the key's origin, which contracts provide through `AtOrigin`.
- The `DomainContract` premise on the memo's origin is replaced by input usability, required of every contract.
- Leaf satisfaction quantifies over every view a head's type realizes; the binder lemma (`BinderSat`) is where realization meanings are shown to agree.
- Open: a scope identity is keyed by the universe parameters and the unsafe/partial flags, while the ghost records parameters only and full-grade judgments require safe declarations, so unsafe or partial checks have no derivations yet; an issued scope identity equal to `ANY_SCOPE` (after 2³²−1 scopes) would be misread as scope-independent.

## Ownership

The definitions in the interface files are shared: a package adds theorem files and proves body cases. It changes a shared definition only as a design decision, reported with its reason. A body-case package proves `Contract.f W names (Proof.Core.body fs)` for its functions under `ih : CoreSpec W names fs`, refining a `True` contract into a real one when its callers need it.

## Remaining body-case packages

Proved: `eval`, `lam_domain`, and the lambda-type case of `instantiate` (`Bodies.lean`).

- Evaluation: `eval_leaf`, `local`, `eval_memo` and its two closures, `eval_compound`, `eval_let`, `eval_let_loop`, `eval_app`, `eval_app_loop`, `eval_lam_args`, `eval_lam_args_loop`, `apply`, `apply_many`, `apply_many_loop`, `apply_elims`, `apply_elims_loop`, `project`, `string_constructor`, `string_list`, `string_list_loop`.
- Reduction: `whnf`, `whnf_loop`, `step` and its closure, `unfold`, `definition`, `native_arithmetic`, `as_nat`, `as_nat_loop`, `iota`, `k_constructor`, `structure_eta`, `structure_eta_loop`, `proof_only_structure`, `proof_only_structure_loop`, `fields_are_proofs` and its closure, `major_premise`, `major_premise_loop`, `same_family_instance`, `same_family_instance_loop`, `quot`.
- Conversion: `conv_types`, `conv`, `conv_loop0` and the closure of `conv`, `conv_step`, `conv_cold`, `conv_unit`, `conv_delta`, `conv_spines`, `conv_spines_loop1`, `probe_spines`, `probe_spines_loop1`, `congruent`, `congruent_step`, `congruent_step_loop`, the closure of `congruent_step` and `under01Boolcongruent_stepclosure`, `conv_pis` and its closure, `conv_lambdas` and its closure, `body_type`, `conv_eta` and its closure, `conv_structure_eta`, `conv_structure_eta_loop`, `proof_irrelevant`, `static_proof`, `signature`, `declared_signature`, `telescope_signature` and its closure.
- Typing: `infer` and its closure, `infer_compound`, its two closures and `infer_compound_loop`, `check_argument`, `value_type` and its closure, `checked_type` and its four closures, `checked_head_type`, `head_type`, `const_type`, `spine_type`, `spine_type_loop`, `instantiate` (Π case), `pi_apply`, `ty_pi`, `ty_value`, `pi_domain`, `type_level` and its two closures, `sort_level`, `is_prop_type` and its two closures, `projection_type`, `projection_type_loop0`, `projection_type_loop0_loop0`, `string_type`.
- Read-back: `quote`, its two closures and the loop of its first closure; their contracts stay `True` unless a client needs one.

Cross-cutting obligations: `Inv` at engine creation (`WorldMatches`, `Engine::new`'s scope entry and `new_local_context`, with the ghost table empty for the new context; installer and native packages); `DefaultStoreSpec` and `StoreClearSpec`; `ClearCarries` for the declaration loop; the spine metadata fact; and the theorems of `SemanticSpec.lean`, starting with `RealizesDenote`, `FreshInvariant`, `BinderSat` and `EvalSound`.

Body packages allocating handles assign their origins as `Inv.extend` does (the join of the parts' origins for a new handle, the existing origin for an interned hit) and record memos at the slot's origin from the callee's `AtOrigin` evidence (`Inv.setDom`).
