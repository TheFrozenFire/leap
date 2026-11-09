# Accepted-history model interfaces

The public target is `RelevantModel V image (Clean history)` for every `SetTheory V`, with one environment image fixed independently of `V`. The source interfaces are `Spec.Public`, `Spec.History`, `Nbe.SemanticReading`, `Nbe.SemanticSpec`, and NAT's `Native.ModelProperties`, `Native.InductiveCoverage`, `Native.CertificateReading`, `Native.SupportSemantics` and `Native.Restriction`. Con-leche's construction is pinned at `e3fd221f1e43826653e210ff725fb2cc3e0d93f0`.

## Public model and representation

| Requirement | Con-leche supplier | Accepted-history bridge |
| --- | --- | --- |
| One valuation `cval` at every universe assignment | `Model.Denotes.cvalOf`, interpreting closed `EnvModel.acval` leaves | Define the valuation in declaration order and preserve meanings of retained declarations. |
| `RelevantModel` membership for clean constants | `Model.ofEnvModelM` derives membership from `type_reads`, `mem_type` and `Denotes_of_denote` | Its membership invariant must be qualified by cleanliness; an arbitrary excluded axiom need not inhabit its type. |
| `RelevantModel` fixes every denotation of `False` to the empty set | `Model.ofEnvModelM.false_empty`, from the reserved leaf | The public condition applies even when the stored `False` is an excluded axiom. Declaration-shape pinning cannot be required for that case. |
| `RelevantModel` interprets `Eq` as set equality | `Model.ofEnvModelM.eq_equality`, `Model.BasisEq` | Retain the equation with the input's positional universe parameters; exact canonical parameter names are not an input requirement. |
| `Reading.t`, `.env`, `.image`, `.locals` | Kernel arena readings and `EnvironmentReads`; these are representation choices, not set-construction results | Retain the exact arena/image association; open local assignments belong to the semantic checker relation. |
| `ReadingMatches.nodes`, `.levels`, `.decls`, `.known` | `WorldMatches`/`StructuralWorldMatches`, syntax storage, complete declaration readings and the actual known lookup | Establish the four representation clauses for the same chosen image and valuation. No membership follows from these clauses alone. |

`HistoryInstalled` supplies ordered boundaries, unique names, complete final bindings, original source association and dependency order. `HistoryChecked` supplies actual checking witnesses, including original opaque/theorem bodies. A plain job may be checked at a later boundary: its witness does not assert a check in the insertion prefix. `CheckedBody`, `CheckedDefinitionValue`, `CheckedConstructorType`, `CheckedRule` and constructor-field certificates retain syntactic derivations and source worlds. Their semantic interpretation in the modeled dependency prefix belongs to the joint construction/soundness argument, rather than following from the existence of these certificates alone.

## Native model-construction hypothesis

`ModelConstructionHypothesis` has three fields. The positive-universe laws are separate fields of `SemWorld`.

| Field | Required data | Con-leche supplier and bridge |
| --- | --- | --- |
| `inductiveCoverage` | A nonempty `InstalledInductiveModel actual cval` | Con-leche's covered declaration fold and block construction supply the pattern; the raw image requires an explicit metadata/representation bridge. |
| `cvalParameterLocality` | Agreement of `cval n` whenever assignments agree on the stored declaration's parameters | Interpret `EnvModel.acval_params`; use positional parameter transport when source and installed parameter names differ. |
| `conservativeSupportConstruction` | For every matching version/package: resolution of clean actual types; `RelevantValuation` of `versionSupportExtension` at the same `cval`; a verified model of the fixed certificate source; and `SupportInterpretation` into the extension | NAT supplies fresh placement, lookup retention, renaming and restriction (`ModelConstructionHypothesis.restrict`). Constructing the auxiliary valuation and replaying fixed-source checks remain semantic inputs to this field. Fresh syntax placement alone does not construct its model. |

`VersionCertificateSource` requires `image` and `enrichment`; enrichment preserves the fixed loader image's declaration skeleton and projection availability. `InstalledInductiveModel` requires `checked`, `enrichment`, `model`, `frame`, `lfpBlocks`, `agrees` and `coverage`. Its `model` is a full `ConLeche.Model.EnvModel` over `checked`. `agrees` identifies the public `cval` with interpretation of that carrier's leaves at `frame`. `coverage` must give a recorded `BlockData.toLfp`, membership of the requested name in the complete mutual member list, its exact `caps.all`, a `BlockDeclarationKey`, and `BlockModelAt` for every stored inductive.

`BlockDeclarationKey` requires `members`, `formers` and `constructors`: member counts; exact stored parameter/constructor order; former telescopes and result sorts; and constructor signatures with their field readings. `BlockModelAt` requires all eleven fields: `names`, `idxOk`, `maps`, `fitAcc`, `fibre`, `leaf`, `ctor`, `resIdxFit`, `carrier`, `mkZero` and `mkInj`. `blockModelAt_of_stages` and `blockModelAt_of_records` assemble these from checked stage facts. Accessibility and least-fixed-point construction are supplied by `SetModel.Access`, `SetTheory.Derive.LfpTuple` and the inductive block modules. `Model.Inductives.declBlock` carries the checked block through the uniform installation stages. These theorems consume con-leche's stage/run certificates, not the Rust installer's successful return directly.

Con-leche's `LfpCover` covers inductives other than primitive `Quot` and tracks ownership/order while carrying `lfpBlocks`; it is not itself the declaration-keyed `BlockModelAt` witness required by NAT. Quotient primitives need their separate basis model. Recorded coverage must also survive supplied recursor replacement and omitted-recursor pruning.

## Semantic-world laws

| `SemWorld` field | Model content | Con-leche supplier and bridge |
| --- | --- | --- |
| `reads` | The four `ReadingMatches` clauses | Arena/image representation above. |
| `constTyped` | Membership of every declared constant at matching universe arity | `EnvModelM.constType` and `Rules.Infer.const_sound` supply the full-model version. The kernel interface needs an explicit treatment of excluded constants. |
| `delta` | A safe definition equals its supplied body's denotation | `EnvModelM.defn_reads` / `AcvalDefnInst`, `harvestDefn`, and denotation functionality. |
| `native` | Authorized arithmetic equals the interpreted native result | NAT's fixed-version certificates and conservative-support transport; con-leche has `NatOps`, `DivMod`, `NatStep` and the model rule inputs. |
| `recursor` | The stored rule computes under `RecFires`, with constructor/family pins and the K condition | Block recursor construction, `RecRules`, `BlockRecLaw` and `Rules.IotaSound`; align the Rust rule's source check and installed RHS. |
| `quotLift`, `quotInd` | Quotient computation with both declared telescopes satisfied | `Model.BasisQuot`, including its fired quotient laws, and the pure quotient values. |
| `recursorPositive` | At a positive family sort, major membership and constructor equality recover fitting fields at the recursor's parameters and give computation | Derive from `BlockModelAt.fibre`, `.carrier`, `.ctor`, `.mkInj` and the recursor law, including the application's domain conditions. The model's ordinary recursor equation alone is insufficient. |
| `quotLiftPositive`, `quotIndPositive` | Positive-level class membership recovers representative membership in the eliminator's domain and gives computation even with different constructor parameters | Derive from the quotient carrier/constructor representation and fired laws. No such conclusion follows merely from matching declaration syntax. |
| `projCtor` | The field projection of a fitting constructor is the selected field | The tuple/sum representation, `TowerOk` and projection-table laws; translate zero-based input field indices to `field (i + 1)`. |
| `structEta` | A member of an eligible structure equals reconstruction from its fields | `CapsOk`, `EtaFamiliesClosed` and the tuple/block eta constructions, aligned with the kernel's structure criterion. |

The carrier needed to reuse these suppliers has eight `EnvModel` fields: `wf`, `acval`, `cval_closed`, `basis_pinned`, `proj_ok`, `rec_ctors`, `acval_params` and `acval_wellDenoted`. The stronger `EnvModelM` has `base2`, `type_reads`, `type_wellDenotedTy`, `mem_type`, `defn_reads`, `nat_heads`, `nat_ops`, `div_mod`, `eq_law`, `caps_ok`, `rec_rules`, `reduce_ops`, `tower_ok`, `ind_strict`, `lfpBlocks` and `lfp_ok`. The last clause includes `LfpClause`, `LfpStored`, `LfpReads`, `LfpCtorReads` and `LfpCaps` for every recorded block. `RulesInputs` projects the constant, recursor, capability, projection and inductive-fibre laws and supplies the arithmetic rows. `Semantics.WellDenoted` records hereditary domain/typing conditions; it supplies preservation lemmas, not automatic truthfulness of arbitrary checked-history syntax.

## Declaration-step interfaces and owners

Con-leche provides `EnvModel.empty`, `EnvModelM.empty`, `EnvModelOk.empty`, `lfpCover_empty` and `Spec.relevantModel_empty` for the empty case. Its definition, theorem and opaque steps are `harvestDefn`, `harvestThm` and `harvestOpaque`; approved axioms use the axiom/basis construction; quotient primitives use `declBasisPB_quotK`; general blocks use `declBlock`. `declStep_preserves` composes those steps and `Model.ofEnvModelM` exports the public model. These steps use con-leche's `DeclRun` certificates and its accepted declaration shapes.

The kernel-side named handoffs are:

- **Checked-prefix interpretation (SEM3/MC):** interpret each exported full type/body/rule check in its modeled dependency world, retaining its source-world and positional-parameter links. A theorem assuming the final `SemWorld` cannot construct that same final `SemWorld` without a prefix/joint induction.
- **Block installation evidence (IND3/MC):** group formers, constructors and recursors in their actual mutual order, retain common parameter telescopes, positivity trees, result-index checks, conditional field-universe bounds, rule checks and restoration substitutions. MC constructs the operator and its accessible block model from this evidence.
- **Reserved-declaration evidence (installer/builtins proofs):** expose successful `builtins.validate` for clean reserved constants, including approved axiom signatures, while preserving acceptance and semantic exclusion of arbitrary other axioms. Positional universe renaming needs an explicit bridge to canonical pins.
- **Fixed-source replay (NAT/MC):** relate each version's complete fixed source to its certificate carrier, produce the verified source model, and prove `SupportInterpretation` at the constructed actual valuation. Package matching and fresh placement supply structural premises only.
- **Declaration input (typed API):** retain the named arena/history association, optional original bodies, input dependencies and final coverage. This interface has no byte-reading requirement.

## Concrete obstruction to the full-carrier interface

`kernel/verification/counterexamples/axiom-false.ndjson` is the seven-line history declaring structural names `False` and `bad`, the expressions `Prop` and `False`, and the axioms `False : Prop` and `bad : False`. `parse.rs::excluded_axioms_are_still_accepted` checks acceptance at thread counts 1, 2 and 16. `builtins::validate` deliberately accepts these nonapproved axioms before reserved-shape validation. `Clean` excludes both constants. A relevant model may therefore assign `False` the empty set without requiring a member for `bad`.

`ModelConstructionHypothesis.inductiveCoverage` nevertheless requires an `InstalledInductiveModel` of this exact image, even though it has no inductives. Its `CertificateEnrichment.constants` preserves the `.axiomInfo` kind of `False`, because `certificateSkeleton` changes no axiom. Its `model.basis_pinned` requires any stored structural `False`, irrespective of kind, to equal con-leche's `pinnedInfo falseName`, which is `.indInfo`. These constructors cannot be equal. Consequently this accepted history cannot have the required enriched carrier; no choice of set valuation or least-fixed-point blocks repairs the contradiction.

Independently, combining the public `False` law with unconditional `SemWorld.constTyped` for `bad` would put its valuation in the empty set. The semantic constant-typing interface must account for excluded constants before it can be supplied for every accepted history. Restricting only the final `RelevantModel` membership clause leaves this conflict intact. This is an interface obstruction to the proposed construction, not a counterexample to the clean membership target.
