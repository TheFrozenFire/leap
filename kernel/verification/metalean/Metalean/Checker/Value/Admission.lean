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
one clause per step of `ideas/inductive-admission.md`, without referencing the executable
analyser's intermediate structures (`RawCtorShape`, `AuxKey`).

`RawSound.lean` embeds these clauses directly into `RawDeclCertified` and proves each clause
from the corresponding admission check in `stepRawDecl`, so deleting any admission check breaks
the soundness proof.

Current coverage: Steps 1–4 (names/safety/reservation, formers & shared parameters in `E` with
canonical annotation gadgets, exact syntactic uniformity with literal dependencies, and
constructor literal telescopes & written codomains). Steps 5–13 follow in subsequent landings.
-/

@[expose] public section

namespace Metalean.Checker.Value

open Lean (Name)
open Fast (FLevel)

/-! ### Step 1: Names, safety, and reservation (`ideas/inductive-admission.md` §1) -/

/-- Step 1 specification for non-inductive declarations (`.axiom`, `.def`, `.theorem`,
`.opaque`, `.quot`): safety, duplicate-free universe binders, freshness in `E`, reserved
quotient-name protection, and absence of the `_nested` root in names, types, and values. -/
def AdmitStep1Decl (table : Std.HashMap Name KBinding) : Export.Decl → Prop
  | .«axiom» c isUnsafe =>
    isUnsafe = false ∧
    hasRootName "_nested" c.name = false ∧
    isReservedQuotName c.name = false ∧
    exprHasRootName "_nested" c.type = false ∧
    c.levelParams.Nodup ∧
    table.get? c.name = none
  | .«def» c value safety _ =>
    safety = .safe ∧
    hasRootName "_nested" c.name = false ∧
    isReservedQuotName c.name = false ∧
    exprHasRootName "_nested" c.type = false ∧
    exprHasRootName "_nested" value = false ∧
    c.levelParams.Nodup ∧
    table.get? c.name = none
  | .«theorem» c value =>
    hasRootName "_nested" c.name = false ∧
    isReservedQuotName c.name = false ∧
    exprHasRootName "_nested" c.type = false ∧
    exprHasRootName "_nested" value = false ∧
    c.levelParams.Nodup ∧
    table.get? c.name = none
  | .«opaque» c value isUnsafe =>
    isUnsafe = false ∧
    hasRootName "_nested" c.name = false ∧
    isReservedQuotName c.name = false ∧
    exprHasRootName "_nested" c.type = false ∧
    exprHasRootName "_nested" value = false ∧
    c.levelParams.Nodup ∧
    table.get? c.name = none
  | .quot c kind =>
    c.name = expectedQuotName kind ∧
    exprHasRootName "_nested" c.type = false ∧
    c.levelParams.Nodup ∧
    table.get? c.name = none
  | .«inductive» _ _ _ => True

/-- Step 1 specification for an inductive block (`ideas/inductive-admission.md` §1):
- nonempty block, uniformly safe across all families, constructors, and recursors;
- duplicate-free shared universe parameters across all families and constructors, and duplicate-free
  universe parameters on every recursor;
- all family, constructor, and generated recursor names (`T_s.rec`, `T_0.rec_1..N`, including
  omitted recursors) are pairwise distinct, fresh in predecessor `E`, and free of `_nested` and
  reserved quotient names;
- no submitted former type, constructor type, recursor type, or rule RHS mentions `_nested`;
- flat constructor records biject with ordered family constructor lists;
- supplied recursors form a duplicate-free subset of generated recursors closed under omitted names. -/
def AdmitStep1Ind (table : Std.HashMap Name KBinding)
    (types : List Export.InductiveType) (ctors : List Export.Constructor)
    (recs : List Export.Recursor) (numNested : Nat) : Prop :=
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
    ty.isReflexive = first.isReflexive ∧
    exprHasRootName "_nested" ty.type = false) ∧
  (∀ c ∈ ctors,
    c.levelParams = lps ∧
    c.numParams = first.numParams ∧
    exprHasRootName "_nested" c.type = false) ∧
  (∀ r ∈ recs,
    r.levelParams.Nodup ∧
    exprHasRootName "_nested" r.type = false ∧
    ∀ rule ∈ r.rules, exprHasRootName "_nested" rule.rhs = false) ∧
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
    ∀ rule ∈ r.rules, mentionsAnyName omittedRecNames rule.rhs = false)

/-! ### Step 2: Former telescope and shared parameters (`ideas/inductive-admission.md` §2) -/

/-- Step 2 specification for an inductive block in predecessor `E₀` (`st`):
- first former's `np` shared parameter binders are literal syntactic `Π`s whose written domains
  translate in predecessor `E₀` and, after stripping verified canonical annotation gadgets
  (`KGadgets.detect st.table st.kE`), form a well-formed parameter telescope `P` in `E₀`;
- every submitted former type `ty.type` translates in `E₀` and is well-formed and type-equal in
  `E₀` to `Π P I_s, Sort L` for `ty.numIndices` index binders and one common semantic result sort `L`;
- every original constructor starts with `np` literal syntactic `Π`s whose written parameter domains
  resolve in predecessor `E₀` (excluding the new families!) and form a parameter telescope
  type-equal to `P` in `E₀`. -/
def AdmitStep2Formers {ζ₀ : Sigs} (st : RawState) (E₀ : Env ζ₀)
    (types : List Export.InductiveType) (ctors : List Export.Constructor) : Prop :=
  ∃ first, types.head? = some first ∧
  let lps := first.levelParams
  let ℓ := lps.length
  let np := first.numParams
  let kg := KGadgets.detect st.table st.kE
  ∃ (firstParamExprs : Array Export.Expr) (firstRest : Export.Expr)
    (kParams : Array KExpr) (pTele' : Expr ζ₀ ℓ 0) (uP : Level ℓ) (blockLevel : FLevel),
    takeForallsDirect? np first.type = some (firstParamExprs, firstRest) ∧
    translateParamsInE st lps (some kg) 0 firstParamExprs.toList = .ok kParams.toList ∧
    KExpr.Denotes E₀ ℓ 0 (kPiTele kParams (.sort .zero)) pTele' ∧
    E₀[.nil] ⊢ pTele' : .sort uP ∧
    (∀ ty ∈ types,
      ∃ (kIdxs : Array KExpr) (kty : KExpr) (ty₀ exp₀ : Expr ζ₀ ℓ 0),
        kIdxs.size = ty.numIndices ∧
        translateExportExpr st ty.levelParams List.nil false none 0 ty.type = .ok kty ∧
        KExpr.Denotes E₀ ℓ 0 kty ty₀ ∧
        KExpr.Denotes E₀ ℓ 0 (kPiTele kParams (kPiTele kIdxs (.sort blockLevel))) exp₀ ∧
        E₀[.nil] ⊢ ty₀ ≡ exp₀ typ) ∧
    (∀ c ∈ ctors,
      ∃ (cParamExprs : Array Export.Expr) (cRest : Export.Expr)
        (cParams : Array KExpr) (cTele' pTeleC' : Expr ζ₀ ℓ 0),
        takeForallsDirect? np c.type = some (cParamExprs, cRest) ∧
        translateParamsInE st lps none 0 cParamExprs.toList = .ok cParams.toList ∧
        KExpr.Denotes E₀ ℓ 0 (kPiTele cParams (.sort .zero)) cTele' ∧
        KExpr.Denotes E₀ ℓ 0 (kPiTele kParams (.sort .zero)) pTeleC' ∧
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

/-! ### Step 4: Constructor telescope and result (`ideas/inductive-admission.md` §4) -/

/-- Step 4 specification: every original constructor has declared `induct`/`cidx`/`numParams`,
`np + c.numFields` literal outer `Π`s, and written codomain spine `owner.{ps} P indices` with
`np + ty.numIndices` arguments, literal shared parameter variables `P[0..np-1]`, and target
indices syntactically free of all primary families (including via projections and literals). -/
def AdmitStep4CtorShape (types : List Export.InductiveType) (ctors : List Export.Constructor) :
    Prop :=
  ∃ first, types.head? = some first ∧
  let sortNames := types.map (·.name)
  let lps := first.levelParams
  let np := first.numParams
  ∀ ty ∈ types, ∀ (cIdx : Nat) (cn : Name), ty.ctors[cIdx]? = some cn →
    ∃ ctor ∈ ctors,
      ctor.name = cn ∧
      ctor.induct = ty.name ∧
      ctor.cidx = cIdx ∧
      ctor.numParams = np ∧
      ∃ (cParamExprs : Array Export.Expr) (ctorRest : Export.Expr),
        takeForallsDirect? np ctor.type = some (cParamExprs, ctorRest) ∧
        let (cFields, ctorCod) := peelForallsDirect ctorRest
        let (codHd, codArgs) := spineOfExport ctorCod
        cFields.size = ctor.numFields ∧
        codHd = .const ty.name (lps.map Export.Level.param) ∧
        codArgs.length = np + ty.numIndices ∧
        (∀ p < np, codArgs[p]? = some (.bvar (np + cFields.size - 1 - p))) ∧
        (∀ t ∈ codArgs.drop np, hasOcc sortNames t = false)

end Metalean.Checker.Value
