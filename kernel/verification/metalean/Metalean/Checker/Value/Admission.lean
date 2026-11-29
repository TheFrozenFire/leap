/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Raw

/-!
# Declarative Specification of Declaration Admission (`ideas/inductive-admission.md`)

States the source-level admission specification directly on submitted `Export.Decl` terms,
one clause per step of `ideas/inductive-admission.md`:

- Step 1 (`AdmitStep1Decl`, `AdmitStep1Ind`): names, safety, `_nested` table invariant,
  generated-rule omission closure, and permanent reservation of omitted recursor names.
- Step 2 (`AdmitStep2Formers`): first former literal shared parameters, raw `E`-scope of
  written parameter domains, predecessor typing and conversion of formers and constructor
  parameters in `E₀`, pinned to the installed `KInductive` components.
- Step 3 (`AdmitStep3Uniformity`): exact syntactic uniformity walk with own-projection and
  `Nat`/`String` literal-dependency checks.
- Step 4 (`AdmitStep4CtorShape`): literal constructor telescopes and written codomains,
  constructor typing in the genuine family-only world `E_F`, and supplied recursor typing
  and comparison in the genuine constructor-only world `E_C`.
- Step 5 (`AdmitStep5Positivity`): certified full-kernel WHNF positivity and target-index
  recursive-field independence in the genuine family-only world `E_Ftemp` over both primary
  and specialized copied constructors, plus `isRec`/`isReflexive` agreement before WHNF.
- Step 6 (`AdmitStep6NestedDiscovery`): syntactic source nested discovery over retained public
  `indSources`, structural owner-prefix on copied siblings, and typing of all dropped container
  arguments in `E_F`.
- Step 7 (`AdmitStep7KeysAndPresentation`): structural raw-level keys (`RawAuxKey`), contiguous
  sibling allocation, 256-view cap, and both conservative unsupported-fragment guards
  (`has_own_prefix` and `group_order` acyclicity).

`RawSound.lean` embeds every clause into `RawDeclCertified` and proves each from the
corresponding executable check in `stepRawDecl`. Steps 8–13 follow in subsequent landings.
-/

@[expose] public section

namespace Metalean.Checker.Value

open Lean (Name)
open Fast (FLevel)

/-! ### Step 1: Names, safety, reservation, and `_nested` invariant (`ideas/inductive-admission.md` §1) -/

/-- No `_nested`-rooted name is present anywhere in `table` (`ideas/inductive-admission.md` §1). -/
def TableNoNested (table : Std.HashMap Name KBinding) : Prop :=
  ∀ nm b, table.get? nm = some b → hasRootName "_nested" nm = false

/-- Step 1 specification for non-inductive declarations (`.axiom`, `.def`, `.theorem`,
`.opaque`, `.quot`): safety, duplicate-free universe binders, freshness in `table` (including
refusal of `.reserved` omitted recursor names), reserved quotient-name protection, non-`_nested`
declaration name, and `TableNoNested table` (so no submitted term can resolve a `_nested` name). -/
def AdmitStep1Decl (table : Std.HashMap Name KBinding) : Export.Decl → Prop
  | .«axiom» c isUnsafe =>
    TableNoNested table ∧
    isUnsafe = false ∧
    hasRootName "_nested" c.name = false ∧
    isReservedQuotName c.name = false ∧
    c.levelParams.Nodup ∧
    table.get? c.name = none
  | .«def» c _ safety _ =>
    TableNoNested table ∧
    safety = .safe ∧
    hasRootName "_nested" c.name = false ∧
    isReservedQuotName c.name = false ∧
    c.levelParams.Nodup ∧
    table.get? c.name = none
  | .«theorem» c _ =>
    TableNoNested table ∧
    hasRootName "_nested" c.name = false ∧
    isReservedQuotName c.name = false ∧
    c.levelParams.Nodup ∧
    table.get? c.name = none
  | .«opaque» c _ isUnsafe =>
    TableNoNested table ∧
    isUnsafe = false ∧
    hasRootName "_nested" c.name = false ∧
    isReservedQuotName c.name = false ∧
    c.levelParams.Nodup ∧
    table.get? c.name = none
  | .quot c kind =>
    TableNoNested table ∧
    c.name = expectedQuotName kind ∧
    c.levelParams.Nodup ∧
    table.get? c.name = none
  | .«inductive» _ _ _ => TableNoNested table

/-- Step 1 specification for an inductive block (`ideas/inductive-admission.md` §1):
- `TableNoNested table` and `TableNoNested table'`;
- nonempty block, uniformly safe across all families, constructors, and recursors;
- duplicate-free shared universe parameters across all families and constructors, and duplicate-free
  universe parameters on every recursor;
- all family, constructor, and generated recursor names (`T_s.rec`, `T_0.rec_1..N`, including
  omitted recursors) are pairwise distinct, fresh in predecessor `table`, and free of `_nested`
  and reserved quotient names;
- flat constructor records biject with ordered family constructor lists;
- supplied recursors form a duplicate-free subset of generated recursors closed under references
  in both the generated oriented rules (`kI.recDirectDeps`) and the submitted recursor signatures/RHSs;
- every omitted generated recursor name is permanently marked `.reserved` in `table'`. -/
def AdmitStep1Ind (table table' : Std.HashMap Name KBinding) (kI : KInductive)
    (types : List Export.InductiveType) (ctors : List Export.Constructor)
    (recs : List Export.Recursor) (numNested : Nat) : Prop :=
  TableNoNested table ∧
  TableNoNested table' ∧
  ∃ first, types.head? = some first ∧
  let lps := first.levelParams
  let sortNames := types.map (·.name)
  let genRecs := genRecNames types numNested
  let allNames := allIndBlockNames types numNested
  let suppliedRecNames := recs.map (·.name)
  let omittedRecNames := genRecs.filter fun rn => !suppliedRecNames.contains rn
  (∀ ty ∈ types, ty.isUnsafe = false) ∧
  (∀ c ∈ ctors, c.isUnsafe = false) ∧
  (∀ r ∈ recs, r.isUnsafe = false) ∧
  lps.Nodup ∧
  (∀ ty ∈ types,
    ty.levelParams = lps ∧
    ty.numParams = first.numParams ∧
    ty.all = sortNames ∧
    ty.isRec = first.isRec ∧
    ty.isReflexive = first.isReflexive) ∧
  (∀ c ∈ ctors,
    c.levelParams = lps ∧
    c.numParams = first.numParams) ∧
  (∀ r ∈ recs, r.levelParams.Nodup) ∧
  allNames.Nodup ∧
  (∀ nm ∈ allNames,
    table.get? nm = none ∧
    hasRootName "_nested" nm = false ∧
    isReservedQuotName nm = false) ∧
  ctors.length = (types.flatMap (·.ctors)).length ∧
  (∀ ty ∈ types, ∀ (cIdx : Nat) (cn : Name), ty.ctors[cIdx]? = some cn →
    ∃ ctor ∈ ctors, ctor.name = cn ∧ ctor.induct = ty.name ∧ ctor.cidx = cIdx) ∧
  suppliedRecNames.Nodup ∧
  (∀ r ∈ recs,
    r.name ∈ genRecs ∧
    mentionsAnyName omittedRecNames r.type = false ∧
    ∀ rule ∈ r.rules, mentionsAnyName omittedRecNames rule.rhs = false) ∧
  (∀ r ∈ recs, ∀ sNat, recTargetName first sortNames sNat = some r.name →
    ∀ dep ∈ kI.recDirectDeps sNat,
      ∃ depName, recTargetName first sortNames dep = some depName ∧ depName ∈ suppliedRecNames) ∧
  (∀ rn ∈ omittedRecNames, table'.get? rn = some .reserved)

/-! ### Step 2: Former telescope and shared parameters (`ideas/inductive-admission.md` §2) -/

/-- Step 2 specification for an inductive block in predecessor `E₀` (`st`), pinned to the
installed `kI` components (`kI.nlevels`, `kI.params`, `kI.level`, `kI.indices`):
- first former's `np` shared parameter binders are literal syntactic `Π`s whose written domains
  contain no occurrence of active block families (`hasOcc sortNames = false`, independent of the
  translator), translate in `E₀`, and after stripping verified canonical annotation gadgets
  (`KGadgets.detect st.table st.kE`) equal `kI.params` and form a well-formed telescope in `E₀`;
- every submitted former type `ty.type` at sort `s` translates in `E₀` and is well-formed and
  type-equal in `E₀` to `Π kI.params, Π kI.indices[s], Sort kI.level` with `kI.indices[s].size = ty.numIndices`;
- every original constructor starts with `np` literal syntactic `Π`s whose written parameter
  domains contain no occurrence of active block families (`hasOcc sortNames = false`), resolve in
  predecessor `E₀` (never `F`), and form a parameter telescope type-equal to `kI.params` in `E₀`. -/
def AdmitStep2Formers {ζ₀ : Sigs} (st : RawState) (E₀ : Env ζ₀) (kI : KInductive)
    (types : List Export.InductiveType) (ctors : List Export.Constructor) : Prop :=
  ∃ first, types.head? = some first ∧
  let lps := first.levelParams
  let ℓ := lps.length
  let np := first.numParams
  let sortNames := types.map (·.name)
  let kg := KGadgets.detect st.table st.kE
  kI.nlevels = ℓ ∧
  ∃ (firstParamExprs : Array Export.Expr) (firstRest : Export.Expr)
    (pTele' : Expr ζ₀ ℓ 0) (uP : Level ℓ),
    takeForallsDirect? np first.type = some (firstParamExprs, firstRest) ∧
    (∀ dom ∈ firstParamExprs.toList, hasOcc sortNames dom = false) ∧
    translateParamsInE st lps (some kg) 0 firstParamExprs.toList = .ok kI.params.toList ∧
    KExpr.Denotes E₀ ℓ 0 (kPiTele kI.params (.sort .zero)) pTele' ∧
    E₀[.nil] ⊢ pTele' : .sort uP ∧
    (∀ (s : Nat) (ty : Export.InductiveType), types[s]? = some ty →
      ∃ (kIdxs : Array KExpr) (kty : KExpr) (ty₀ exp₀ : Expr ζ₀ ℓ 0),
        kI.indices[s]? = some kIdxs ∧
        kIdxs.size = ty.numIndices ∧
        translateExportExpr st ty.levelParams List.nil false none 0 ty.type = .ok kty ∧
        KExpr.Denotes E₀ ℓ 0 kty ty₀ ∧
        KExpr.Denotes E₀ ℓ 0 (kPiTele kI.params (kPiTele kIdxs (.sort kI.level))) exp₀ ∧
        E₀[.nil] ⊢ ty₀ ≡ exp₀ typ) ∧
    (∀ c ∈ ctors,
      ∃ (cParamExprs : Array Export.Expr) (cRest : Export.Expr)
        (cParams : Array KExpr) (cTele' pTeleC' : Expr ζ₀ ℓ 0),
        takeForallsDirect? np c.type = some (cParamExprs, cRest) ∧
        (∀ dom ∈ cParamExprs.toList, hasOcc sortNames dom = false) ∧
        translateParamsInE st lps none 0 cParamExprs.toList = .ok cParams.toList ∧
        KExpr.Denotes E₀ ℓ 0 (kPiTele cParams (.sort .zero)) cTele' ∧
        KExpr.Denotes E₀ ℓ 0 (kPiTele kI.params (.sort .zero)) pTeleC' ∧
        E₀[.nil] ⊢ cTele' ≡ pTeleC' typ)

/-! ### Step 3: Uniformity (`ideas/inductive-admission.md` §3) -/

/-- Step 3 specification: every original constructor type as written (including parameter domains
and dead `let`s) satisfies the exact syntactic uniformity walk `checkUniform` (including
own-projection and `Nat`/`String` literal dependency exclusions). -/
def AdmitStep3Uniformity (types : List Export.InductiveType) (ctors : List Export.Constructor) :
    Prop :=
  ∃ first, types.head? = some first ∧
  let sortNames := types.map (·.name)
  ∀ c ∈ ctors, checkUniform sortNames first.levelParams first.numParams 0 c.type = true

/-! ### Step 4: Constructor telescope, result, and staged worlds `F` & `C` (`ideas/inductive-admission.md` §4) -/

/-- Step 4 specification:
- every original constructor has declared `induct`/`cidx`/`numParams`, `np + c.numFields` literal
  outer `Π`s matching `kc.ordinary.size + kc.recursive.size`, and written codomain spine
  `owner.{ps} P indices` with `np + ty.numIndices` arguments, literal shared parameter variables
  `P[0..np-1]`, and target indices syntactically free of all primary families;
- **Genuine family-only world `F` (`E_F`):** extending `E₀` by ONLY the `m` primary formers as
  opaque axioms yields a well-formed denoting environment `E_F` in which every original
  constructor `c.type` translates and inhabits a sort (`E_F[.nil] ⊢ ctyF : .sort uF`);
- **Genuine constructor-only world `C` (`E_C`):** extending `E_F` by ONLY the primary constructors
  as opaque axioms yields a well-formed denoting environment `E_C` (with zero new recursors, ι, K,
  projections, unit-η/structure-η, or literal privileges) in which every supplied recursor `r.type`
  translates and is type-equal in `E_C` to its expected recursor type (`E_C[.nil] ⊢ rtyC ≡ expC typ`). -/
def AdmitStep4CtorShape (st : RawState) (kI : KInductive)
    (types : List Export.InductiveType) (ctors : List Export.Constructor)
    (recs : List Export.Recursor) : Prop :=
  ∃ first, types.head? = some first ∧
  let sortNames := types.map (·.name)
  let lps := first.levelParams
  let ℓ := lps.length
  let np := first.numParams
  (∀ (s : Nat) (ty : Export.InductiveType), types[s]? = some ty →
    ∀ (cIdx : Nat) (cn : Name), ty.ctors[cIdx]? = some cn →
      ∃ ctor ∈ ctors,
        ctor.name = cn ∧
        ctor.induct = ty.name ∧
        ctor.cidx = cIdx ∧
        ctor.numParams = np ∧
        (∃ kc, kI.ctors[s]?.bind (·[cIdx]?) = some kc ∧
          ctor.numFields = kc.ordinary.size + kc.recursive.size) ∧
        ∃ (cParamExprs : Array Export.Expr) (ctorRest : Export.Expr),
          takeForallsDirect? np ctor.type = some (cParamExprs, ctorRest) ∧
          let (cFields, ctorCod) := peelForallsDirect ctorRest
          let (codHd, codArgs) := spineOfExport ctorCod
          cFields.size = ctor.numFields ∧
          codHd = .const ty.name (lps.map Export.Level.param) ∧
          codArgs.length = np + ty.numIndices ∧
          (∀ p < np, codArgs[p]? = some (.bvar (np + cFields.size - 1 - p))) ∧
          (∀ t ∈ codArgs.drop np, hasOcc sortNames t = false)) ∧
  (∃ (stF : RawState) (ζF : Sigs) (E_F : Env ζF),
    EnvWF E_F ∧ KEnv.Denotes stF.kE E_F ∧ st.ka.Valid E_F ∧
    stF.kE.size = st.kE.size + types.length ∧
    (∀ s (ty : Export.InductiveType), types[s]? = some ty →
      stF.table.get? ty.name = some (.const (st.kE.size + s) ℓ)) ∧
    (∀ c ∈ ctors,
      ∃ (kctyF : KExpr) (ctyF : Expr ζF ℓ 0) (uF : Level ℓ),
        translateExportExpr stF c.levelParams List.nil false none 0 c.type = .ok kctyF ∧
        KExpr.Denotes E_F ℓ 0 kctyF ctyF ∧
        E_F[.nil] ⊢ ctyF : .sort uF) ∧
    (∃ (stC : RawState) (ζC : Sigs) (E_C : Env ζC) (ctorFlatPos : Std.HashMap (Nat × Nat) Nat),
      EnvWF E_C ∧ KEnv.Denotes stC.kE E_C ∧ st.ka.Valid E_C ∧
      (∀ (s : Nat) (ty : Export.InductiveType), types[s]? = some ty →
        ∀ (cIdx : Nat) (cn : Name), ty.ctors[cIdx]? = some cn →
          ∃ cPos, ctorFlatPos.get? (s, cIdx) = some cPos ∧
            stC.table.get? cn = some (.const cPos ℓ)) ∧
      (∀ r ∈ recs,
        let expectedNl := if kI.largeElim then kI.nlevels + 1 else kI.nlevels
        ∃ (krtyC expRecTyC : KExpr) (rtyC expC : Expr ζC expectedNl 0),
          translateExportExpr stC r.levelParams List.nil false none 0 r.type = .ok krtyC ∧
          KExpr.Denotes E_C expectedNl 0 krtyC rtyC ∧
          KExpr.Denotes E_C expectedNl 0 expRecTyC expC ∧
          E_C[.nil] ⊢ rtyC ≡ expC typ)))

/-! ### Step 5: Positivity & field exchange in `F_temp` (`ideas/inductive-admission.md` §§5, 9) -/

/-- Step 5 specification:
- There exists a genuine well-formed family-only extension `E_Ftemp` (`stFtemp`) adding the `m`
  primary family formers and `N = kI.auxSorts.size` specialized auxiliary formers as opaque
  axioms extending `E₀` (with zero new constructors, recursors, projections, K, or structure-η);
- Under the syntactic source discovery output `disc`, `checkStep5Positivity` certifies every field
  of every primary and copied auxiliary constructor via full-kernel WHNF & conversion in `E_Ftemp`
  (never allocating new views during positivity WHNF), checks target-index active-freedom and
  recursive-field independence on both primary and auxiliary constructors, and computes `isRec`/
  `isReflexive` over all expanded source constructors before positivity WHNF agreeing with
  `first.isRec` and `first.isReflexive`. -/
def AdmitStep5Positivity (st : RawState) (kI : KInductive)
    (types : List Export.InductiveType) (ctors : List Export.Constructor) : Prop :=
  ∃ first, types.head? = some first ∧
  let sortNames := types.map (·.name)
  let lps := first.levelParams
  let np := first.numParams
  ∃ (disc : DiscoveryResult) (stFPrimary stFtemp : RawState) (auxKSpecs : Array AuxKSpec)
    (ζFt : Sigs) (E_Ftemp : Env ζFt),
    runNestedDiscovery st lps sortNames np types ctors = .ok disc ∧
    buildFTempEnv st first kI.params kI.indices kI.level types disc.auxQueue =
      .ok (stFPrimary, stFtemp, auxKSpecs) ∧
    EnvWF E_Ftemp ∧ KEnv.Denotes stFtemp.kE E_Ftemp ∧ st.ka.Valid E_Ftemp ∧
    stFtemp.kE.size = st.kE.size + types.length + disc.auxQueue.size ∧
    disc.auxQueue.size = kI.auxSorts.size ∧
    (∃ (pVsE : List Val) (pCtxE : VCtx) (inferSt0 : Store) (metaOrders : Array (Array (Array Nat))),
      checkStep5Positivity st stFtemp first kI.params kI.indices pVsE pCtxE inferSt0
        types ctors disc auxKSpecs =
        .ok (kI.ctors, metaOrders, kI.auxSorts, first.isRec, first.isReflexive))

/-! ### Step 6: Nested-occurrence discovery & specialization (`ideas/inductive-admission.md` §6) -/

/-- Step 6 specification on the submitted block and retained public `st.indSources`:
- FIFO syntactic source discovery terminates within `maxNestedViews` (`256`) with `N = kI.auxSorts.size`
  ordered auxiliary views;
- Every auxiliary view `key = (cPos, cSort, ls, ds)` references an earlier admitted inductive
  `src` in `st.indSources` with matching level and parameter arities, where EVERY copied sibling
  `J ∈ src.all` satisfies structural owner-prefix `nameHasPrefix J cn = true` on every installed
  public constructor `cn` of `J`;
- In the genuine family-only world `E_F` (`stFPrimary`), every dropped container parameter `d_j ∈ ds`
  translates and denotes a well-typed inhabitant of the container's `j`-th instantiated parameter
  type in `E_F` (including phantom arguments). -/
def AdmitStep6NestedDiscovery (st : RawState) (kI : KInductive)
    (types : List Export.InductiveType) (ctors : List Export.Constructor) : Prop :=
  ∃ first, types.head? = some first ∧
  let sortNames := types.map (·.name)
  let lps := first.levelParams
  let ℓ := lps.length
  let np := first.numParams
  ∃ (disc : DiscoveryResult) (stFPrimary stFtemp : RawState) (auxKSpecs : Array AuxKSpec)
    (ζF : Sigs) (E_F : Env ζF),
    runNestedDiscovery st lps sortNames np types ctors = .ok disc ∧
    disc.auxQueue.size = kI.auxSorts.size ∧
    disc.auxQueue.size ≤ maxNestedViews ∧
    disc.auxQueue.toList.Nodup ∧
    (∀ key ∈ disc.auxQueue.toList,
      ∃ src, st.indSources.get? key.containerPos = some src ∧
        key.sort < src.all.length ∧
        src.ctors.size = src.all.length ∧
        key.levels.length = src.levelParams.length ∧
        key.params.length = src.numParams ∧
        (∀ (s' : Nat) (jName : Name) (sCtors : Array (Name × Export.Expr)),
          src.all[s']? = some jName → src.ctors[s']? = some sCtors →
          ∀ p ∈ sCtors.toList, nameHasPrefix jName p.1 = true)) ∧
    buildFTempEnv st first kI.params kI.indices kI.level types disc.auxQueue =
      .ok (stFPrimary, stFtemp, auxKSpecs) ∧
    EnvWF E_F ∧ KEnv.Denotes stFPrimary.kE E_F ∧ st.ka.Valid E_F ∧
    (∀ a (ha : a < disc.auxQueue.size),
      let key := disc.auxQueue[a]
      ∃ (kIa : KInductive) (spec : AuxKSpec),
        st.kE[key.containerPos]? = some (.inductive kIa) ∧
        auxKSpecs[a]? = some spec ∧
        spec.levels.size = kIa.nlevels ∧
        spec.paramsInF.size = kIa.params.size ∧
        (∀ j (hj : j < key.params.length),
          ∃ kdF, spec.paramsInF[j]? = some kdF ∧
            translateExportExpr stFPrimary lps List.nil false none np (key.params[j]) = .ok kdF))

/-! ### Step 7: Auxiliary keys, contiguous siblings & conservative guards (`ideas/inductive-admission.md` §7) -/

/-- Step 7 specification:
- Discovered auxiliary keys are pairwise distinct under exact structural `RawAuxKey` equality
  (never semantic level equivalence or defeq) and bounded by `maxNestedViews` (`256`);
- Allocated sibling groups `g ∈ disc.groups` partition `[0, N)` into contiguous slices
  `[g.base, g.base + g.size)` in `src.all` order;
- Both conservative unsupported-fragment guards hold (no ordinary group satisfies `has_own_prefix`,
  and the directed dependency graph between distinct ordinary groups is acyclic). -/
def AdmitStep7KeysAndPresentation (st : RawState) (kI : KInductive)
    (types : List Export.InductiveType) (ctors : List Export.Constructor) : Prop :=
  ∃ first, types.head? = some first ∧
  let sortNames := types.map (·.name)
  ∃ disc : DiscoveryResult,
    runNestedDiscovery st first.levelParams sortNames first.numParams types ctors = .ok disc ∧
    disc.auxQueue.size = kI.auxSorts.size ∧
    disc.auxQueue.size ≤ maxNestedViews ∧
    disc.auxQueue.toList.Nodup ∧
    (∀ g ∈ disc.groups.toList,
      g.base + g.size ≤ disc.auxQueue.size ∧
      ∀ off < g.size,
        ∃ key, disc.auxQueue[g.base + off]? = some key ∧
          key.containerPos = g.containerPos ∧
          key.sort = off ∧
          key.params = g.params) ∧
    (∀ g ∈ disc.groups.toList, groupHasOwnPrefix g = false) ∧
    ordinaryGroupsAcyclic disc.groups disc.auxReplaced = true

end Metalean.Checker.Value
