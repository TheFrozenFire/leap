/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Check
public import Metalean.Checker.Value.AccelVerify
public import Metalean.Export.Driver
public import Metalean.Export.Normalize
public import Metalean.Frontend.Lookup

/-!
# Executable Raw `Export.Decl` Front End for the Value Kernel

Translates raw `Export.Decl` streams (lean4export NDJSON) directly into the
value kernel (`KEnv`, `KAccel`, `KDecl`, `KExpr`), including:
- Internal `PUnit` seed at position 0 (invisible in `NameTable`) for generalized
  derived projections (`KExpr.proj`).
- Arbitrary-arity named heads (`KExpr.head`) and closed λ-wrappers for
  interleaved constructor field orders (`metaOrder`).
- In-kernel inductive block analysis for both ordinary and nested inductives
  (field classification, BFS discovery & specialization of nested containers,
  auxiliary views & IH slots, ordinary-field level inference, `rec` / `rec_1`
  naming).
- `Nat`/`Bool`/`String` literal package detection.
- Pure list-based stream checker (`checkRawDecls`); the proved streaming runner
  (`checkRawStreamRun` / `checkRawStream`) lives in `RawSound.lean`.
-/

@[expose] public section

namespace Metalean.Checker.Value

open Lean (Name)
open Fast (FLevel)
open Frontend (Failure)
open Export (Declaration Declarations DriverM)

/-! ### Internal `PUnit` seed -/

/-- Canonical `PUnit.{u} : Sort u` block seeded at position `0` (invisible in `NameTable`). -/
def kPUnitBlock : KInductive where
  nlevels := 1
  params := #[]
  indices := #[#[]]
  level := .param 0
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[] }]]
  auxSorts := #[]

/-! ### Name bindings and environment state -/

/-- Binding of a visible safe Lean declaration name in `RawState`. -/
inductive KBinding where
  | const (pos nlevels : Nat)
  | ind (pos sort : Nat)
  | ctor (pos sort ctorIdx : Nat) (metaOrder : Array Nat)
  | recr (pos : Nat) (sort : Sum Nat Nat) (metaOrders : Array (Array (Array Nat)))
  | quot (pos : Nat) (kind : KQuotKind)
  deriving Inhabited

/-- Whether an inductive block's recursor eliminates into arbitrary universes (has a motive
universe parameter), matching Lean's `eliminates_only_into_prop` (`kernel/src/inductive.rs`). -/
def KInductive.largeElim (kI : KInductive) : Bool :=
  kLevelLe kI.nlevels (.succ .zero) kI.level || (kI.nsorts == 1 && kI.isSubsingleton)

/-- Mutable-style state of the executable value-kernel raw stream checker. -/
structure RawState where
  kE : KEnv
  ka : KAccel
  table : Std.HashMap Name KBinding
  defs : Export.Definitions
  /-- Map from `(indPos, sort)` to each constructor's `metaOrder` (for `.proj` and `.recr`). -/
  ctorOrders : Std.HashMap (Nat × Nat) (Array (Array Nat))
  /-- Map from `(indPos, sort)` to each constructor's public Lean name (for auxiliary recursor rules). -/
  ctorNames : Std.HashMap (Nat × Nat) (Array Name) := ∅
  fuel : Nat
  deriving Inhabited

def RawState.initial (fuel : Nat := 10000) : RawState where
  kE := #[.inductive kPUnitBlock]
  ka := { punitPos? := some 0 }
  table := ∅
  defs := ∅
  ctorOrders := ∅
  ctorNames := ∅
  fuel := fuel

/-! ### Level translation & scope helpers -/

def translateExportLevel (lps : List Name) : Export.Level → Except Failure FLevel
  | .zero => pure .zero
  | .succ l => return .succ (← translateExportLevel lps l)
  | .max l₁ l₂ => return .max (← translateExportLevel lps l₁) (← translateExportLevel lps l₂)
  | .imax l₁ l₂ => return .imax (← translateExportLevel lps l₁) (← translateExportLevel lps l₂)
  | .param name =>
    match lps.idxOf? name with
    | some p => pure (.param p)
    | none => throw (.reject .unknownLevelParam)

def translateExportLevels (lps : List Name) (us : List Export.Level) :
    Except Failure (Array FLevel) := do
  let rs ← us.mapM (translateExportLevel lps)
  pure rs.toArray

def checkFreshNames (table : Std.HashMap Name KBinding) (names : List Name) :
    Except Failure Unit := do
  if names.eraseDups.length != names.length then throw (.reject .duplicateName)
  if names.any table.contains then throw (.reject .duplicateName)

def checkLevelParamsUnique (lps : List Name) : Except Failure Unit := do
  if lps.eraseDups.length != lps.length then throw (.reject .duplicateLevelParam)

/-- Whether `nm` has root prefix `root` (e.g. `_nested`). -/
def hasRootName (root : String) : Name → Bool
  | .str .anonymous s => s == root
  | .str p _ | .num p _ => hasRootName root p
  | .anonymous => false

/-- Whether any constant or projection owner in `e` has root prefix `root`. -/
def exprHasRootName (root : String) : Export.Expr → Bool
  | .bvar _ | .sort _ | .natLit _ | .stringLit _ => false
  | .const nm _ => hasRootName root nm
  | .proj nm _ s => hasRootName root nm || exprHasRootName root s
  | .app f a | .lam f a | .forallE f a => exprHasRootName root f || exprHasRootName root a
  | .letE t v b => exprHasRootName root t || exprHasRootName root v || exprHasRootName root b

/-- Reserved Lean quotient primitive names (`kernel/src/builtins.rs:78-83`). -/
def isReservedQuotName (nm : Name) : Bool :=
  nm == `Quot || nm == `Quot.mk || nm == `Quot.lift || nm == `Quot.ind

/-- Reject reserved `_nested` prefix and reserved quotient names on non-`.quot` declarations. -/
def checkNonQuotDeclName (nm : Name) : Except Failure Unit := do
  if hasRootName "_nested" nm || isReservedQuotName nm then
    throw (.reject .shape)

/-- Map `Export.Hints` to the value kernel's δ-unfolding height order:
`opaque` (0) < `regular h` (`min (h + 1) (abbrevDeltaHeight - 1)`) < `abbrev` (`abbrevDeltaHeight`),
matching `kernel/src/nbe.rs::delta_rank`. -/
def hintsToHeight : Export.Hints → Nat
  | .opaque => 0
  | .regular h => min (h + 1) (abbrevDeltaHeight - 1)
  | .abbrev => abbrevDeltaHeight

def isIdentityOrderArr (mo : Array Nat) (k : Nat) : Bool :=
  mo.size == k && (List.range k).all fun i => mo[i]? == some i

/-- Build `toMeta` (leanPos → metaPos) and `toLean` (metaPos → leanPos) arrays of length `k`.
`mo[m] = leanPos` maps canonical (meta) position `m` to Lean source field position. -/
def orderMapsArr? (mo : Array Nat) (k : Nat) : Option (Array Nat × Array Nat) :=
  if mo.size != k then none
  else
    let toLean := mo
    let init : Array (Option Nat) := Array.replicate k none
    let filled := (List.range k).foldl (fun (acc? : Option (Array (Option Nat))) m =>
      acc?.bind fun acc =>
        match mo[m]? with
        | some lp =>
          if lp < k && (acc[lp]?.join).isNone then some (acc.set! lp (some m))
          else none
        | none => none) (some init)
    filled.bind fun arr =>
      (arr.mapM id).map fun toMeta => (toMeta, toLean)

/-! ### Closed λ-wrappers for interleaved constructor/recursor field orders -/

/-- Build a closed λ-wrapper for constructor `(pos, s, c)` with non-identity `metaOrder`.
Takes `nparams` params then `nf + nr` fields in Lean source order, and applies
`.ctor pos s c fls ps fds recFds` in canonical order. -/
def buildPermCtorWrapper (kI : KInductive) (pos s c : Nat) (fls : Array FLevel)
    (mo : Array Nat) : Except Failure KExpr := do
  let some kc := kI.ctors[s]?.bind (·[c]?) | throw .internal
  let np := kI.params.size
  let nf := kc.ordinary.size
  let nr := kc.recursive.size
  let k := nf + nr
  let some (toMeta, toLean) := orderMapsArr? mo k | throw .internal
  let paramTys := kI.params.map (·.instSubst fls #[] 0)
  -- At lean field position `o` (`0 ≤ o < k`), scope is `np + o`:
  -- param `p` is `bvar (o + np - 1 - p)`
  -- canonical field `m` (whose leanPos is `lp = toLean[m] < o`) is `bvar (o - 1 - lp)`
  let fieldTys ← (Array.ofFn fun o : Fin k => o).mapM fun o => do
    let some m := toMeta[o.val]? | throw .internal
    let psSub := kBlockVars o.val np
    if hm : m < nf then
      let fdsSub ← (Array.ofFn fun j : Fin m => j).mapM fun j => do
        let some lp := toLean[j.val]? | throw .internal
        pure (if lp < o.val then KExpr.bvar (o.val - 1 - lp) else KExpr.bvar 0)
      pure (kc.ordinary[m].type.instSubst fls (psSub ++ fdsSub) 0)
    else
      let r := m - nf
      let some krf := kc.recursive[r]? | throw .internal
      let fdsSub ← (Array.ofFn fun j : Fin nf => j).mapM fun j => do
        let some lp := toLean[j.val]? | throw .internal
        pure (if lp < o.val then KExpr.bvar (o.val - 1 - lp) else KExpr.bvar 0)
      let rfTy := kRecFieldTypeExpr pos kI nf krf
      pure (rfTy.instSubst fls (psSub ++ fdsSub) 0)
  let psVars := kBlockVars k np
  let fdsVars ← (Array.ofFn fun f : Fin nf => f).mapM fun f => do
    let some lp := toLean[f.val]? | throw .internal
    pure (KExpr.bvar (k - 1 - lp))
  let recVars ← (Array.ofFn fun r : Fin nr => r).mapM fun r => do
    let some lp := toLean[nf + r.val]? | throw .internal
    pure (KExpr.bvar (k - 1 - lp))
  let body := KExpr.ctor pos s c fls psVars fdsVars recVars
  pure (kLamTele paramTys (kLamTele fieldTys body))

/-- Peel exactly `n` syntactic Π-binders from a `KExpr`. -/
def peelPiK : Nat → KExpr → Except Failure (Array KExpr × KExpr)
  | 0, e => pure (#[], e)
  | n + 1, .forallE d b => do
    let (ds, r) ← peelPiK n b
    pure (#[d] ++ ds, r)
  | _, _ => throw .internal

/-- Permute one minor premise (primary or auxiliary) at `mi` with `k` fields, `nIhs` IHs,
and field order `mo`, updating both `outerTys[np + nm + mi]` and `minorArgs[mi]`. -/
def permuteMinorAt (ℓ np nm nmin nidx arity mi k nIhs : Nat) (mo : Array Nat)
    (canonTys outerTys minorArgs : Array KExpr) :
    Except Failure (Array KExpr × Array KExpr) := do
  if isIdentityOrderArr mo k then
    pure (outerTys, minorArgs)
  else
    let some (toMeta, toLean) := orderMapsArr? mo k | throw .internal
    let binderPos := np + nm + mi
    let some canonMinorTy := canonTys[binderPos]? | throw .internal
    -- `canonMinorTy` has `k` canonical field binders followed by `nIhs` IH binders
    let (mTys, mRet) ← peelPiK (k + nIhs) canonMinorTy
    let outerMinorFieldTys ← (Array.ofFn fun o : Fin k => o).mapM fun o => do
      let some m := toMeta[o.val]? | throw .internal
      let some mt := mTys[m]? | throw .internal
      let sub ← (Array.ofFn fun j : Fin m => j).mapM fun j => do
        let some lp := toLean[j.val]? | throw .internal
        pure (if lp < o.val then KExpr.bvar (o.val - 1 - lp) else KExpr.bvar 0)
      let outerSub := kBlockVars o.val binderPos
      pure (mt.instSubst (FLevel.params ℓ) (outerSub ++ sub) 0)
    let fieldSubAt (extra : Nat) : Except Failure (Array KExpr) :=
      (Array.ofFn fun j : Fin k => j).mapM fun j => do
        let some lp := toLean[j.val]? | throw .internal
        pure (KExpr.bvar (extra + (k - 1 - lp)))
    let outerIhTys ← (Array.ofFn fun r : Fin nIhs => r).mapM fun r => do
      let some it := mTys[k + r.val]? | throw .internal
      let fsub ← fieldSubAt r.val
      let outerSub := kBlockVars (k + r.val) binderPos
      let ihSub := kBlockVars 0 r.val
      pure (it.instSubst (FLevel.params ℓ) (outerSub ++ fsub ++ ihSub) 0)
    let fsubRet ← fieldSubAt nIhs
    let outerSubRet := kBlockVars (k + nIhs) binderPos
    let ihSubRet := kBlockVars 0 nIhs
    let outerRet := mRet.instSubst (FLevel.params ℓ) (outerSubRet ++ fsubRet ++ ihSubRet) 0
    let outerTys' := outerTys.set! binderPos (kPiTele outerMinorFieldTys (kPiTele outerIhTys outerRet))
    let shiftToBody := arity - binderPos
    let bodyMTys := mTys.mapIdx fun j ty => ty.lift j shiftToBody
    let minorVar := KExpr.bvar (k + nIhs + 1 + nidx + (nmin - 1 - mi))
    let leanFieldArgs ← (Array.ofFn fun o : Fin k => o).mapM fun o => do
      let some m := toMeta[o.val]? | throw .internal
      pure (KExpr.bvar (nIhs + (k - 1 - m)))
    let ihArgs := kBlockVars 0 nIhs
    let wrappedMinor := kLamTele bodyMTys (kApps (kApps minorVar leanFieldArgs) ihArgs)
    pure (outerTys', minorArgs.set! mi wrappedMinor)

/-- Compute the Lean-order recursor binder telescope `outerTys` and canonical minor arguments
`minorArgs` for recursor `(pos, sNat)` at levels `(fls, fl)`, permuting both primary and
auxiliary minors whose constructors have non-identity field order. -/
def buildPermRecrOuterTys (kE : KEnv)
    (ctorOrders : Std.HashMap (Nat × Nat) (Array (Array Nat)))
    (kI : KInductive) (ℓ pos : Nat) (sNat : Sum Nat Nat)
    (fls : Array FLevel) (fl : FLevel) (metaOrders : Array (Array (Array Nat))) :
    Except Failure (Array KExpr × Array KExpr) := do
  -- Extract the canonical recursor telescope types from `headTypeKExpr`!
  let some (lsEnv, canonPiTy) := headTypeKExpr kE (.recr pos sNat fls fl) | throw .internal
  -- Peel `arity` binders from `canonPiTy.instSubst lsEnv #[] 0`
  let nidx ← match sNat with
    | .inl s₀ => match kI.indices[s₀]? with | some idx => pure idx.size | none => throw .internal
    | .inr a => match kI.auxSorts[a]? with | some ka => pure ka.nindices | none => throw .internal
  let np := kI.params.size
  let nm := kI.motiveCount
  let nmin := kI.minorCount
  let arity := np + nm + nmin + nidx + 1
  let (canonTys, _) ← peelPiK arity (canonPiTy.instSubst lsEnv #[] 0)
  let mut outerTys := canonTys
  let mut minorArgs : Array KExpr := Array.ofFn fun i : Fin nmin =>
    KExpr.bvar (1 + nidx + (nmin - 1 - i.val))
  -- 1. Primary minors
  for s₀ in [:kI.nsorts] do
    let some cs := kI.ctors[s₀]? | throw .internal
    for c in [:cs.size] do
      let some kc := cs[c]? | throw .internal
      let k := kc.ordinary.size + kc.recursive.size
      let some mo := metaOrders[s₀]?.bind (·[c]?) | throw (.reject .shape)
      let mi := kI.primaryMinorOffset s₀ + c
      let (o', m') ← permuteMinorAt ℓ np nm nmin nidx arity mi k kc.recursive.size mo
        canonTys outerTys minorArgs
      outerTys := o'
      minorArgs := m'
  -- 2. Auxiliary minors (permuting container constructors with non-identity field order!)
  for a in [:kI.auxSorts.size] do
    let some kaux := kI.auxSorts[a]? | throw .internal
    let some sOrdersA := ctorOrders.get? (kaux.containerPos, kaux.sort) | throw (.reject .shape)
    for c in [:kaux.ctors.size] do
      let some kac := kaux.ctors[c]? | throw .internal
      let k := kac.ctorNfields + kac.ctorNrecFields
      let some moA := sOrdersA[c]? | throw (.reject .shape)
      let mi := kI.auxMinorOffset a + c
      let (o', m') ← permuteMinorAt ℓ np nm nmin nidx arity mi k kac.ihFieldPos.size moA
        canonTys outerTys minorArgs
      outerTys := o'
      minorArgs := m'
  pure (outerTys, minorArgs)

/-- Build a closed λ-wrapper for recursor `(pos, sNat)` when any primary or auxiliary
constructor has a non-identity `metaOrder`. -/
def buildPermRecrWrapper (kE : KEnv)
    (ctorOrders : Std.HashMap (Nat × Nat) (Array (Array Nat)))
    (kI : KInductive) (ℓ pos : Nat) (sNat : Sum Nat Nat)
    (fls : Array FLevel) (fl : FLevel) (metaOrders : Array (Array (Array Nat))) :
    Except Failure KExpr := do
  let (outerTys, minorArgs) ← buildPermRecrOuterTys kE ctorOrders kI ℓ pos sNat fls fl metaOrders
  let nidx ← match sNat with
    | .inl s₀ => match kI.indices[s₀]? with | some idx => pure idx.size | none => throw .internal
    | .inr a => match kI.auxSorts[a]? with | some ka => pure ka.nindices | none => throw .internal
  let np := kI.params.size
  let nm := kI.motiveCount
  let nmin := kI.minorCount
  let psVars := kBlockVars (nm + nmin + nidx + 1) np
  let msVars := kBlockVars (nmin + nidx + 1) nm
  let isVars := kBlockVars 1 nidx
  let majVar := KExpr.bvar 0
  let body := KExpr.recr pos sNat fls fl psVars msVars minorArgs isVars majVar
  pure (kLamTele outerTys body)

/-! ### Translating `Export.Expr` to `KExpr` -/

/-- Translate a raw `Export.Expr` in `st` at level params `lps`, under `scopeDepth` binders.
When `saturateInds = true` (used inside inductive headers so `NoRec` and positivity see `.ind`
directly), fully applied inductive formers emit `KExpr.ind`; otherwise all canonical heads emit
`KExpr.head`.
Optional `selfSorts` maps names of the currently-being-analyzed inductive block to `(selfPos, s)`
(used when analyzing nested container parameters and recursive fields).
Optional `bvarMap` remaps free `bvar`s above `localDepth` (used for field reordering during
inductive analysis). -/
partial def translateExportExpr (st : RawState) (lps : List Name)
    (selfSorts : List (Name × Nat × Nat) := [])
    (saturateInds : Bool := false)
    (bvarMap? : Option (Nat → Option Nat) := none)
    (localDepth : Nat := 0) (e : Export.Expr) : Except Failure KExpr :=
  if bvarMap?.isNone && !saturateInds && selfSorts.isEmpty then
    (goMemo localDepth e).run' {}
  else
    go localDepth e
where
  spineOf : Export.Expr → Export.Expr × List Export.Expr
    | .app f a =>
      let (h, as) := spineOf f
      (h, as ++ [a])
    | x => (x, [])
  applyList (f : KExpr) (args : List KExpr) : KExpr :=
    args.foldl KExpr.app f
  translateConstHead (name : Name) (us : List Export.Level) (args : List KExpr) :
      Except Failure KExpr := do
    if let some (_, selfPos, s) := selfSorts.find? (·.1 == name) then
      let fls ← translateExportLevels lps us
      if fls.size != lps.length then throw (.reject .arity)
      return applyList (.head (.ind selfPos s fls)) args
    match st.table.get? name with
    | none => throw (.reject (.unknownName name))
    | some (.const pos nlevels) =>
      let fls ← translateExportLevels lps us
      unless fls.size == nlevels do throw (.reject .arity)
      pure (applyList (.const pos fls) args)
    | some (.ind pos s) =>
      let some (KEntry.inductive kI) := st.kE[pos]? | throw .internal
      let fls ← translateExportLevels lps us
      unless fls.size == kI.nlevels do throw (.reject .arity)
      if saturateInds then
        let some idxTele := kI.indices[s]? | throw .internal
        let np := kI.params.size
        let ni := idxTele.size
        if np + ni ≤ args.length then
          let arr := args.toArray
          return applyList (.ind pos s fls (arr.extract 0 np) (arr.extract np (np + ni)))
            (args.drop (np + ni))
      pure (applyList (.head (.ind pos s fls)) args)
    | some (.ctor pos s c mo) =>
      let some (KEntry.inductive kI) := st.kE[pos]? | throw .internal
      let some kc := kI.ctors[s]?.bind (·[c]?) | throw .internal
      let fls ← translateExportLevels lps us
      unless fls.size == kI.nlevels do throw (.reject .arity)
      let k := kc.ordinary.size + kc.recursive.size
      if isIdentityOrderArr mo k then
        pure (applyList (.head (.ctor pos s c fls)) args)
      else
        let wrap ← buildPermCtorWrapper kI pos s c fls mo
        pure (applyList wrap args)
    | some (.recr pos sNat metaOrders) =>
      let some (KEntry.inductive kI) := st.kE[pos]? | throw .internal
      let (fl, fls) ←
        if kI.largeElim then
          match us with
          | u :: rest =>
            if rest.length == kI.nlevels then
              pure (← translateExportLevel lps u, ← translateExportLevels lps rest)
            else throw (.reject .arity)
          | [] => throw (.reject .arity)
        else
          if us.length == kI.nlevels then
            pure (.zero, ← translateExportLevels lps us)
          else throw (.reject .arity)
      let allPrimId := (List.range kI.nsorts).all fun s₀ =>
        match kI.ctors[s₀]? with
        | some cs => (List.range cs.size).all fun c =>
          match cs[c]? with
          | some kc =>
            let k := kc.ordinary.size + kc.recursive.size
            match metaOrders[s₀]?.bind (·[c]?) with
            | some mo => isIdentityOrderArr mo k
            | none => false
          | none => true
        | none => true
      let allAuxId := (List.range kI.auxSorts.size).all fun a =>
        match kI.auxSorts[a]? with
        | some kaux =>
          match st.ctorOrders.get? (kaux.containerPos, kaux.sort) with
          | some sOrdersA => (List.range kaux.ctors.size).all fun c =>
            match kaux.ctors[c]?, sOrdersA[c]? with
            | some kac, some moA => isIdentityOrderArr moA (kac.ctorNfields + kac.ctorNrecFields)
            | _, _ => false
          | none => false
        | none => true
      if allPrimId && allAuxId then
        pure (applyList (.head (.recr pos sNat fls fl)) args)
      else
        let wrap ← buildPermRecrWrapper st.kE st.ctorOrders kI lps.length pos sNat fls fl metaOrders
        pure (applyList wrap args)
    | some (.quot pos kind) =>
      let fls ← translateExportLevels lps us
      let expected := match kind with | .lift => 2 | _ => 1
      unless fls.size == expected do throw (.reject .arity)
      pure (applyList (.head (.quot pos kind fls)) args)
  goMemo (d : Nat) (e : Export.Expr) :
      StateT (Std.HashMap (Nat × Export.HashExpr) KExpr) (Except Failure) KExpr := do
    match e with
    | .bvar i =>
      if i < d then pure (.bvar i) else throw (.reject .unboundVariable)
    | .sort l => return .sort (← translateExportLevel lps l)
    | .natLit n =>
      match st.ka.natPos? with
      | some np => pure (.natLit np n)
      | none => throw (.decline .literal)
    | .stringLit s =>
      match st.ka.strPos? with
      | some sa => pure (.strLit sa.pos s)
      | none => throw (.decline .literal)
    | _ =>
      let key : Nat × Export.HashExpr := (if e.looseMask == 0 then 0 else d, ⟨e⟩)
      if let some hit := (← get).get? key then
        return hit
      let res ← match e with
        | .const name us => translateConstHead name us List.nil
        | .app f a => return .app (← goMemo d f) (← goMemo d a)
        | .lam t b => return .lam (← goMemo d t) (← goMemo (d + 1) b)
        | .forallE t b => return .forallE (← goMemo d t) (← goMemo (d + 1) b)
        | .letE t v b => return .letE (← goMemo d t) (← goMemo d v) (← goMemo (d + 1) b)
        | .proj typeName idx s => do
          let ks ← goMemo d s
          let some (.ind pos sort) := st.table.get? typeName | throw (.reject (.unknownName typeName))
          let some (KEntry.inductive kI) := st.kE[pos]? | throw .internal
          let some cs := kI.ctors[sort]? | throw (.reject .shape)
          unless cs.size == 1 do throw (.reject .shape)
          let some kc := cs[0]? | throw .internal
          let nf := kc.ordinary.size
          let nr := kc.recursive.size
          let some sOrders := st.ctorOrders.get? (pos, sort) | throw (.reject .shape)
          let some mo := sOrders[0]? | throw (.reject .shape)
          let some (toMeta, _) := orderMapsArr? mo (nf + nr) | throw .internal
          let some m := toMeta[idx]? | throw (.reject .arity)
          let fieldIdx : Sum Nat Nat := if m < nf then .inl m else .inr (m - nf)
          let some punitPos := st.ka.punitPos? | throw .internal
          pure (.proj punitPos pos sort fieldIdx ks)
        | _ => throw .internal
      modify fun m => m.insert key res
      pure res
  go (d : Nat) : Export.Expr → Except Failure KExpr
    | .bvar i =>
      if i < d then pure (.bvar i)
      else match bvarMap? with
        | some f =>
          match f (i - d) with
          | some mapped => pure (.bvar (d + mapped))
          | none => throw (.reject .unboundVariable)
        | none => throw (.reject .unboundVariable)
    | .sort l => do return .sort (← translateExportLevel lps l)
    | .const name us => translateConstHead name us List.nil
    | e@(.app _ _) => do
      if saturateInds then
        let (hd, args) := spineOf e
        match hd with
        | .const name us =>
          let kargs ← args.mapM (go d)
          translateConstHead name us kargs
        | _ =>
          let kf ← go d (match e with | .app f _ => f | _ => e)
          let ka ← go d (match e with | .app _ a => a | _ => e)
          pure (.app kf ka)
      else
        match e with
        | .app f a => return .app (← go d f) (← go d a)
        | _ => throw .internal
    | .lam t b => do return .lam (← go d t) (← go (d + 1) b)
    | .forallE t b => do return .forallE (← go d t) (← go (d + 1) b)
    | .letE t v b => do return .letE (← go d t) (← go d v) (← go (d + 1) b)
    | .natLit n =>
      match st.ka.natPos? with
      | some np => pure (.natLit np n)
      | none => throw (.decline .literal)
    | .stringLit s =>
      match st.ka.strPos? with
      | some sa => pure (.strLit sa.pos s)
      | none => throw (.decline .literal)
    | .proj typeName idx s => do
      let ks ← go d s
      let some (.ind pos sort) := st.table.get? typeName | throw (.reject (.unknownName typeName))
      let some (KEntry.inductive kI) := st.kE[pos]? | throw .internal
      let some cs := kI.ctors[sort]? | throw (.reject .shape)
      unless cs.size == 1 do throw (.reject .shape)
      let some kc := cs[0]? | throw .internal
      let nf := kc.ordinary.size
      let nr := kc.recursive.size
      let some sOrders := st.ctorOrders.get? (pos, sort) | throw (.reject .shape)
      let some mo := sOrders[0]? | throw (.reject .shape)
      let some (toMeta, _) := orderMapsArr? mo (nf + nr) | throw .internal
      let some m := toMeta[idx]? | throw (.reject .arity)
      let fieldIdx : Sum Nat Nat := if m < nf then .inl m else .inr (m - nf)
      let some punitPos := st.ka.punitPos? | throw .internal
      pure (.proj punitPos pos sort fieldIdx ks)

/-! ### Inductive block analysis (ordinary + nested + interleaved fields) -/

def spineOfExport : Export.Expr → Export.Expr × List Export.Expr
  | .app f a =>
    let (h, as) := spineOfExport f
    (h, as ++ [a])
  | e => (e, [])

theorem sizeOf_spineOfExport (e : Export.Expr) :
    sizeOf (spineOfExport e).1 ≤ sizeOf e ∧
    ∀ a ∈ (spineOfExport e).2, sizeOf a < sizeOf e := by
  induction e with
  | app f a ihf _ =>
    simp only [spineOfExport]
    refine ⟨Nat.le_trans ihf.1 (by simp; omega), fun x hx => ?_⟩
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Nat.lt_trans (ihf.2 x hx) (by simp; omega)
    · simp
  | _ => simp [spineOfExport]

/-- Fuelled weak-head β-δ-ζ reduction on raw `Export.Expr` (total; cannot diverge on
unchecked terms). -/
def whnfExportFuel (defs : Export.Definitions) : Nat → Export.Expr → Except Failure Export.Expr
  | 0, _ => throw (.decline .unreducedOccurrence)
  | fuel + 1, .const name ls =>
    match defs.get? name with
    | some (params, value) =>
      if params.length == ls.length then
        whnfExportFuel defs fuel (value.instLevels fun p =>
          ((params.zip ls).lookup p).getD (.param p))
      else pure (.const name ls)
    | none => pure (.const name ls)
  | fuel + 1, .app f a => do
    match ← whnfExportFuel defs fuel f with
    | .lam _ b => whnfExportFuel defs fuel (b.inst a)
    | f' => pure (.app f' a)
  | fuel + 1, .letE _ v b => whnfExportFuel defs fuel (b.inst v)
  | _ + 1, e => pure e

def peelForallsWhnf (defs : Export.Definitions) (whnfFuel : Nat) :
    Nat → Export.Expr → Except Failure (Array Export.Expr × Export.Expr)
  | 0, _ => throw (.decline .unreducedOccurrence)
  | fuel + 1, e => do
    match ← whnfExportFuel defs whnfFuel e with
    | .forallE t b =>
      let (rest, cod) ← peelForallsWhnf defs whnfFuel fuel b
      pure (#[t] ++ rest, cod)
    | e' => pure (#[], e')

def takeForallsDirect? : Nat → Export.Expr → Option (Array Export.Expr × Export.Expr)
  | 0, e => some (#[], e)
  | k + 1, .forallE t b => do
    let (rest, cod) ← takeForallsDirect? k b
    some (#[t] ++ rest, cod)
  | _ + 1, _ => none

def takeForallsDirect (k : Nat) (e : Export.Expr) : Except Failure (Array Export.Expr × Export.Expr) :=
  match takeForallsDirect? k e with
  | some res => pure res
  | none => throw (.reject .arity)

def peelForallsDirect : Export.Expr → Array Export.Expr × Export.Expr
  | .forallE t b =>
    let (rest, cod) := peelForallsDirect b
    (#[t] ++ rest, cod)
  | e => (#[], e)

def mentionsAnyName (names : List Name) : Export.Expr → Bool
  | .bvar _ | .sort _ | .natLit _ | .stringLit _ => false
  | .const n _ => names.contains n
  | .app f a => mentionsAnyName names f || mentionsAnyName names a
  | .lam t b | .forallE t b => mentionsAnyName names t || mentionsAnyName names b
  | .letE t v b => mentionsAnyName names t || mentionsAnyName names v || mentionsAnyName names b
  | .proj _ _ s => mentionsAnyName names s

/-- Literal dependency support names for `Nat` and `String` literals (`ideas/inductive-admission.md` §3). -/
def natLitNames : List Name := [`Nat, `Nat.zero, `Nat.succ]

def strLitNames : List Name :=
  [`Nat, `Nat.zero, `Nat.succ, `String, `String.ofList, `Char, `Char.ofNat, `List, `List.nil, `List.cons]

/-- Syntactic occurrence predicate (`ideas/inductive-admission.md` §5): checks constants,
projection owners, and literal support names. -/
def hasOcc (names : List Name) : Export.Expr → Bool
  | .bvar _ | .sort _ => false
  | .const n _ => names.contains n
  | .proj n _ s => names.contains n || hasOcc names s
  | .app f a | .lam f a | .forallE f a => hasOcc names f || hasOcc names a
  | .letE t v b => hasOcc names t || hasOcc names v || hasOcc names b
  | .natLit _ => names.any natLitNames.contains
  | .stringLit _ => names.any strLitNames.contains

/-- Generated recursor names for an inductive block (`T_0.rec, ..., T_{m-1}.rec, T_0.rec_1, ..., T_0.rec_N`). -/
def genRecNames (types : List Export.InductiveType) (numNested : Nat) : List Name :=
  match types with
  | List.nil => List.nil
  | first :: _ =>
    (types.map fun ty => Name.str ty.name "rec") ++
    ((List.range numNested).map fun a => Name.str first.name s!"rec_{a + 1}")

/-- All public names reserved by an inductive block: families, constructors, and all generated
recursor names including omitted ones (`ideas/inductive-admission.md` §1). -/
def allIndBlockNames (types : List Export.InductiveType) (numNested : Nat) : List Name :=
  (types.map (·.name)) ++ (types.flatMap (·.ctors)) ++ genRecNames types numNested

/-- Verified canonical annotation gadgets in predecessor `E` (`ideas/inductive-admission.md` §2,
`kernel/src/inductive.rs:299-362`): safe 1-level definitions with body `fun (α : Sort u) => α`
(`outParam`, `semiOutParam`) or `fun (α : Sort u) (_ : _) => α` (`optParam`, `autoParam`). -/
structure KGadgets where
  outParamPos? : Option Nat
  semiOutParamPos? : Option Nat
  optParamPos? : Option Nat
  autoParamPos? : Option Nat
  deriving DecidableEq

def KGadgets.detect (table : Std.HashMap Name KBinding) (kE : KEnv) : KGadgets :=
  let findUnary (nm : Name) : Option Nat :=
    match table.get? nm with
    | some (.const pos 1) =>
      match kE[pos]? with
      | some (.«def» 1 _ (.lam (.sort (.param 0)) (.bvar 0)) _) => some pos
      | _ => none
    | _ => none
  let findBinary (nm : Name) : Option Nat :=
    match table.get? nm with
    | some (.const pos 1) =>
      match kE[pos]? with
      | some (.«def» 1 _ (.lam (.sort (.param 0)) (.lam _ (.bvar 1))) _) => some pos
      | _ => none
    | _ => none
  { outParamPos? := findUnary `outParam
    semiOutParamPos? := findUnary `semiOutParam
    optParamPos? := findBinary `optParam
    autoParamPos? := findBinary `autoParam }

/-- Iteratively strip saturated outer applications of verified canonical annotation gadgets. -/
def unannotatedK (g : KGadgets) : KExpr → KExpr
  | e@(.app f a) =>
    match f with
    | .const pos _ =>
      if g.outParamPos? == some pos || g.semiOutParamPos? == some pos then unannotatedK g a else e
    | .app (.const pos _) b =>
      if g.optParamPos? == some pos || g.autoParamPos? == some pos then unannotatedK g b else e
    | _ => e
  | e => e

/-- Synthetic placeholder name for a replaced nested container view `auxIdx` during constructor
analysis. Safe from collision because `_nested` root names are rejected on input declarations. -/
def auxPlaceholderName (auxIdx : Nat) : Name :=
  .num (.str .anonymous "_nested") auxIdx

def parseAuxPlaceholder? : Name → Option Nat
  | .num (.str .anonymous "_nested") idx => some idx
  | _ => none

def mentionsAnyNameOrNested (names : List Name) : Export.Expr → Bool
  | .bvar _ | .sort _ | .natLit _ | .stringLit _ => false
  | .const n _ => names.contains n || (parseAuxPlaceholder? n).isSome
  | .app f a => mentionsAnyNameOrNested names f || mentionsAnyNameOrNested names a
  | .lam t b | .forallE t b => mentionsAnyNameOrNested names t || mentionsAnyNameOrNested names b
  | .letE t v b =>
    mentionsAnyNameOrNested names t || mentionsAnyNameOrNested names v || mentionsAnyNameOrNested names b
  | .proj n _ s => names.contains n || mentionsAnyNameOrNested names s

/-- Whether `e` (under `d` internal binders) mentions a free variable `< shift` (i.e. a
constructor-local variable bound after the block's `nparams` parameters). -/
def hasLocalBelow (shift : Nat) : Nat → Export.Expr → Bool
  | d, .bvar i => d ≤ i && i - d < shift
  | _, .sort _ | _, .const _ _ | _, .natLit _ | _, .stringLit _ => false
  | d, .app f a => hasLocalBelow shift d f || hasLocalBelow shift d a
  | d, .lam t b | d, .forallE t b => hasLocalBelow shift d t || hasLocalBelow shift (d + 1) b
  | d, .letE t v b =>
    hasLocalBelow shift d t || hasLocalBelow shift d v || hasLocalBelow shift (d + 1) b
  | d, .proj _ _ s => hasLocalBelow shift d s

def paramArgsMatch (nparams offset : Nat) (args : List Export.Expr) : Bool :=
  (List.range nparams).all fun p => args[p]? == some (.bvar (nparams + offset - 1 - p))

def levelArgsMatch (lps : List Name) (us : List Export.Level) : Bool :=
  us == lps.map Export.Level.param

/-- Exact syntactic uniformity walk on raw constructor types BEFORE any reduction
(`ideas/inductive-admission.md` §3, `kernel/src/inductive.rs:139-194`): visits parameter domains,
dead `let`s, `.lam`, `.forallE`, `.app`, `.proj`, rejects own projections, and enforces `Nat`/
`String` literal dependency checks. -/
def checkUniform (blockNames lps : List Name) (np : Nat) : Nat → Export.Expr → Bool
  | d, e =>
    let sp := spineOfExport e
    have hsp := sizeOf_spineOfExport e
    match hhd : sp.1 with
    | .const nm us =>
      if blockNames.contains nm then
        decide (sp.2.length ≥ np) &&
        us == lps.map Export.Level.param &&
        decide (d ≥ np) &&
        (List.range np).all (fun i => sp.2[i]? == some (.bvar (d - 1 - i))) &&
        (sp.2.drop np).attach.all (fun ⟨a, ha⟩ =>
          have : sizeOf a < sizeOf e := hsp.2 a (List.mem_of_mem_drop ha)
          checkUniform blockNames lps np d a)
      else
        sp.2.attach.all (fun ⟨a, ha⟩ =>
          have : sizeOf a < sizeOf e := hsp.2 a ha
          checkUniform blockNames lps np d a)
    | .lam t b =>
      have ht : sizeOf t < sizeOf e := by
        have h1 := hsp.1; rw [hhd] at h1; simp at h1; omega
      have hb : sizeOf b < sizeOf e := by
        have h1 := hsp.1; rw [hhd] at h1; simp at h1; omega
      checkUniform blockNames lps np d t &&
      checkUniform blockNames lps np (d + 1) b &&
      sp.2.attach.all (fun ⟨a, ha⟩ =>
        have : sizeOf a < sizeOf e := hsp.2 a ha
        checkUniform blockNames lps np d a)
    | .forallE t b =>
      have ht : sizeOf t < sizeOf e := by
        have h1 := hsp.1; rw [hhd] at h1; simp at h1; omega
      have hb : sizeOf b < sizeOf e := by
        have h1 := hsp.1; rw [hhd] at h1; simp at h1; omega
      checkUniform blockNames lps np d t &&
      checkUniform blockNames lps np (d + 1) b &&
      sp.2.attach.all (fun ⟨a, ha⟩ =>
        have : sizeOf a < sizeOf e := hsp.2 a ha
        checkUniform blockNames lps np d a)
    | .letE t v b =>
      have ht : sizeOf t < sizeOf e := by
        have h1 := hsp.1; rw [hhd] at h1; simp at h1; omega
      have hv : sizeOf v < sizeOf e := by
        have h1 := hsp.1; rw [hhd] at h1; simp at h1; omega
      have hb : sizeOf b < sizeOf e := by
        have h1 := hsp.1; rw [hhd] at h1; simp at h1; omega
      checkUniform blockNames lps np d t &&
      checkUniform blockNames lps np d v &&
      checkUniform blockNames lps np (d + 1) b &&
      sp.2.attach.all (fun ⟨a, ha⟩ =>
        have : sizeOf a < sizeOf e := hsp.2 a ha
        checkUniform blockNames lps np d a)
    | .proj nm _ s =>
      have hs : sizeOf s < sizeOf e := by
        have h1 := hsp.1; rw [hhd] at h1; simp at h1; omega
      !blockNames.contains nm &&
      checkUniform blockNames lps np d s &&
      sp.2.attach.all (fun ⟨a, ha⟩ =>
        have : sizeOf a < sizeOf e := hsp.2 a ha
        checkUniform blockNames lps np d a)
    | .natLit _ =>
      !blockNames.any natLitNames.contains &&
      sp.2.attach.all (fun ⟨a, ha⟩ =>
        have : sizeOf a < sizeOf e := hsp.2 a ha
        checkUniform blockNames lps np d a)
    | .stringLit _ =>
      !blockNames.any strLitNames.contains &&
      sp.2.attach.all (fun ⟨a, ha⟩ =>
        have : sizeOf a < sizeOf e := hsp.2 a ha
        checkUniform blockNames lps np d a)
    | .bvar _ | .sort _ | .app _ _ =>
      sp.2.attach.all (fun ⟨a, ha⟩ =>
        have : sizeOf a < sizeOf e := hsp.2 a ha
        checkUniform blockNames lps np d a)
termination_by _ e => sizeOf e

/-- Key for deduplicating discovered auxiliary container views in BFS order. -/
structure AuxKey where
  containerPos : Nat
  sort : Nat
  levels : Array FLevel
  params : Array KExpr
  deriving BEq

/-- Look up `key` in `queue`, or enqueue ALL mutual sorts `0..kIa.nsorts - 1` of `key.containerPos`
together as one contiguous group in block order (matching Lean's `inductive.cpp` /
`kernel/src/inductive.rs:2451-2464`). Returns the auxiliary index of `key`. -/
def findOrEnqueueAuxGroup (kE : KEnv) (queue : Array AuxKey) (key : AuxKey) :
    Except Failure (Nat × Array AuxKey) := do
  match queue.findIdx? (· == key) with
  | some idx => pure (idx, queue)
  | none =>
    let some (.inductive kIa) := kE[key.containerPos]? | throw .internal
    unless key.sort < kIa.nsorts do throw .internal
    let base := queue.size
    let mut q := queue
    for s' in [:kIa.nsorts] do
      q := q.push { key with sort := s' }
    pure (base + key.sort, q)

/-- Peel a `KExpr` spine `(head, args)` after `kExprHeadWhnf`. -/
def kSpineOf : KExpr → KExpr × Array KExpr
  | .app f a =>
    let (h, as) := kSpineOf f
    (h, as.push a)
  | e => (e, #[])

/-- Fuelled Π-peeling from a `KExpr` using `kExprHeadWhnf` (total; cannot diverge on
unchecked nested parameters). -/
def peelKForalls (kE : KEnv) (ℓ whnfFuel : Nat) :
    Nat → Nat → KExpr → Except Failure (Array KExpr × KExpr)
  | 0, _, _ => throw (.decline .unreducedOccurrence)
  | piFuel + 1, depth, e => do
    match kExprHeadWhnf kE ℓ depth whnfFuel e with
    | .forallE t b =>
      let (rest, cod) ← peelKForalls kE ℓ whnfFuel piFuel (depth + 1) b
      pure (#[t] ++ rest, cod)
    | w => pure (#[], w)

/-- Normalize `.head (.ind ...)` applied to args into `.ind ...` when fully saturated,
so auxiliary-view discovery sees a uniform representation. -/
def asIndHeadApp (kE : KEnv) (e : KExpr) :
    Option (Nat × Nat × Array FLevel × Array KExpr × Array KExpr) :=
  match e with
  | .ind pos s fls ps is => some (pos, s, fls, ps, is)
  | _ =>
    let (h, args) := kSpineOf e
    match h with
    | .head (.ind pos s fls) =>
      match kE[pos]? with
      | some (.inductive kI) =>
        match kI.indices[s]? with
        | some idxTele =>
          let np := kI.params.size
          let ni := idxTele.size
          if args.size == np + ni then
            some (pos, s, fls, args.extract 0 np, args.extract np (np + ni))
          else none
        | none => none
      | _ => none
    | _ => none

/-- Normalize a `KExpr` (possibly containing `.head (.ind selfPos ...)` applied to args)
by turning saturated `selfPos` applications into `.ind selfPos ...`. -/
partial def normalizeSelfInds (selfPos nparams : Nat) (nindices : Array Nat) :
    KExpr → KExpr
  | e@(.app _ _) =>
    let (h, args) := kSpineOf e
    let args' := args.map (normalizeSelfInds selfPos nparams nindices)
    match h with
    | .head (.ind pos s fls) =>
      if pos == selfPos then
        let ni := nindices[s]?.getD 0
        if args'.size == nparams + ni then
          .ind pos s fls (args'.extract 0 nparams) (args'.extract nparams (nparams + ni))
        else kApps h args'
      else kApps h args'
    | _ => kApps (normalizeSelfInds selfPos nparams nindices h) args'
  | .head (.ind pos s fls) =>
    if pos == selfPos && nparams == 0 && (nindices[s]?.getD 0) == 0 then
      .ind pos s fls #[] #[]
    else .head (.ind pos s fls)
  | .ind p s ls ps is =>
    .ind p s ls (ps.map (normalizeSelfInds selfPos nparams nindices))
      (is.map (normalizeSelfInds selfPos nparams nindices))
  | .lam t b => .lam (normalizeSelfInds selfPos nparams nindices t)
      (normalizeSelfInds selfPos nparams nindices b)
  | .forallE t b => .forallE (normalizeSelfInds selfPos nparams nindices t)
      (normalizeSelfInds selfPos nparams nindices b)
  | .letE t v b => .letE (normalizeSelfInds selfPos nparams nindices t)
      (normalizeSelfInds selfPos nparams nindices v)
      (normalizeSelfInds selfPos nparams nindices b)
  | e => e

structure RawOrdField where
  leanPos : Nat
  type : Export.Expr

structure RawRecField where
  leanPos : Nat
  binders : Array Export.Expr
  target : Sum Nat Nat
  indices : Array Export.Expr

structure RawCtorShape where
  ords : Array RawOrdField
  recs : Array RawRecField
  resultIndices : Array Export.Expr

def mkFieldBVarMap (ords : Array RawOrdField) (nparams leanPos targetOrdCount : Nat) :
    Nat → Option Nat := fun k =>
  if k < leanPos then
    let q := leanPos - 1 - k
    match ords.findIdx? (fun f => f.leanPos == q) with
    | some o =>
      if o < targetOrdCount then some (targetOrdCount - 1 - o) else none
    | none => none
  else
    let p := k - leanPos
    if p < nparams then some (targetOrdCount + p) else none

/-- Infer the sort universe level `u` of `ty` in `kE` at `(ℓ, vctx)` under `vs`. -/
def inferFieldSort (kE : KEnv) (ka : KAccel) (ℓ fuel : Nat) (vctx : VCtx)
    (vs : List Val) (ty : KExpr) (st : Store) : Except Failure (FLevel × Store) := do
  let ρ := VEnv.mk (FLevel.params ℓ) vs
  let some (tTy, st1) := inferM kE ka ℓ fuel vctx ty ρ st
    | throw (.reject .shape)
  let some (.sort u, st2) := whnfM kE ka ℓ fuel true vctx tTy st1
    | throw (.reject .shape)
  pure (u, st2)

/-- Syntactic nested container discovery and replacement on raw constructor types BEFORE any
reduction, matching `kernel/src/inductive.rs::Nested::replace_uncached` (lines 2421–2480):
visits `.app`, `.forallE`, `.lam`, `.letE`, `.proj`, enqueues every syntactic prior-inductive
container application whose parameter arguments mention `sortNames` (rejecting constructor-local
variables in container parameters), and replaces it with an opaque `_nested.<auxIdx>` placeholder. -/
def replaceNestedExpr (st : RawState) (lps : List Name) (sortNames : List Name)
    (selfSorts : List (Name × Nat × Nat)) (selfPos nparams : Nat) (nindicesArr : Array Nat) :
    Nat → Export.Expr → StateT (Array AuxKey) (Except Failure) Export.Expr
  | depth, e => do
    let (f, args) := spineOfExport e
    match f with
    | .const nm us =>
      match st.table.get? nm with
      | some (.ind cPos cSort) =>
        match st.kE[cPos]? with
        | some (KEntry.inductive kIa) =>
          let cNp := kIa.params.size
          let cParamExprs := args.take cNp
          if args.length ≥ cNp && cParamExprs.any (mentionsAnyName sortNames) then
            unless depth ≥ nparams do throw (.reject .positivity)
            let shift := depth - nparams
            if cParamExprs.any (hasLocalBelow shift 0) then
              throw (.reject .positivity)
            let cFls ← translateExportLevels lps us
            unless cFls.size == kIa.nlevels do throw (.reject .arity)
            let paramOnlyMap : Nat → Option Nat := fun k =>
              if k < shift then none
              else if k - shift < nparams then some (k - shift)
              else none
            let mut cKParams : Array KExpr := #[]
            for cpe in cParamExprs do
              let kp0 ← translateExportExpr st lps selfSorts true (some paramOnlyMap) 0 cpe
              let kp := normalizeSelfInds selfPos nparams nindicesArr kp0
              cKParams := cKParams.push kp
            let q ← get
            let (auxIdx, q') ← findOrEnqueueAuxGroup st.kE q
              { containerPos := cPos, sort := cSort, levels := cFls, params := cKParams }
            set q'
            let ph := Export.Expr.const (auxPlaceholderName auxIdx) (lps.map Export.Level.param)
            let paramVars := (List.range nparams).map fun p => Export.Expr.bvar (depth - 1 - p)
            return (paramVars ++ args.drop cNp).foldl Export.Expr.app ph
        | _ => pure ()
      | _ => pure ()
    | _ => pure ()
    match e with
    | .app a b =>
      return .app (← replaceNestedExpr st lps sortNames selfSorts selfPos nparams nindicesArr depth a)
        (← replaceNestedExpr st lps sortNames selfSorts selfPos nparams nindicesArr depth b)
    | .forallE a b =>
      return .forallE (← replaceNestedExpr st lps sortNames selfSorts selfPos nparams nindicesArr depth a)
        (← replaceNestedExpr st lps sortNames selfSorts selfPos nparams nindicesArr (depth + 1) b)
    | .lam a b =>
      return .lam (← replaceNestedExpr st lps sortNames selfSorts selfPos nparams nindicesArr depth a)
        (← replaceNestedExpr st lps sortNames selfSorts selfPos nparams nindicesArr (depth + 1) b)
    | .letE a b c =>
      return .letE (← replaceNestedExpr st lps sortNames selfSorts selfPos nparams nindicesArr depth a)
        (← replaceNestedExpr st lps sortNames selfSorts selfPos nparams nindicesArr depth b)
        (← replaceNestedExpr st lps sortNames selfSorts selfPos nparams nindicesArr (depth + 1) c)
    | .proj nm idx a =>
      return .proj nm idx (← replaceNestedExpr st lps sortNames selfSorts selfPos nparams nindicesArr depth a)
    | _ => pure e

/-- Translate a sequence of parameter domain expressions in predecessor `E` (`st`), optionally
stripping verified canonical annotation gadgets (`KGadgets`). -/
def translateParamsInE (st : RawState) (lps : List Name) (strip? : Option KGadgets) :
    Nat → List Export.Expr → Except Failure (List KExpr)
  | _, List.nil => pure List.nil
  | d, e :: rest => do
    let ke ← translateExportExpr st lps List.nil false none d e
    let ke' := match strip? with
      | some kg => unannotatedK kg ke
      | none => ke
    let ks ← translateParamsInE st lps strip? (d + 1) rest
    pure (ke' :: ks)

/-- Step 1 pre-analysis checks (`ideas/inductive-admission.md` §1): nonempty block, uniform safety
(rejecting mixed safety, declining uniformly unsafe blocks), duplicate-free shared universe
parameters, no `_nested` root in any type or rule RHS, constructor list bijection, and
duplicate-free supplied recursor names. Returns the first family `first`. -/
def checkStep1IndPre (types : List Export.InductiveType) (ctors : List Export.Constructor)
    (recs : List Export.Recursor) : Except Failure Export.InductiveType := do
  let first :: _ := types | throw (.reject .shape)
  let safetyBits :=
    (types.map (·.isUnsafe)) ++ (ctors.map (·.isUnsafe)) ++ (recs.map (·.isUnsafe))
  if safetyBits.any id then
    if safetyBits.all id then throw (.decline .unsafe)
    else throw (.reject .shape)
  let lps := first.levelParams
  checkLevelParamsUnique lps
  let nparams := first.numParams
  let sortNames := types.map (·.name)
  unless types.all (fun ty =>
      ty.levelParams == lps &&
      ty.numParams == nparams &&
      ty.all == sortNames &&
      ty.isRec == first.isRec &&
      ty.isReflexive == first.isReflexive &&
      !exprHasRootName "_nested" ty.type) do
    throw (.reject .shape)
  unless ctors.all (fun c =>
      c.levelParams == lps &&
      c.numParams == nparams &&
      !exprHasRootName "_nested" c.type) do
    throw (.reject .shape)
  unless recs.all (fun r =>
      r.levelParams.eraseDups.length == r.levelParams.length &&
      !exprHasRootName "_nested" r.type &&
      r.rules.all (fun rule => !exprHasRootName "_nested" rule.rhs)) do
    throw (.reject .shape)
  unless ctors.length == (types.flatMap (·.ctors)).length do
    throw (.reject .shape)
  unless types.all (fun ty =>
      ty.ctors.zipIdx.all fun (cn, c) =>
        match ctors.find? (·.name == cn) with
        | some ctor => ctor.induct == ty.name && ctor.cidx == c
        | none => false) do
    throw (.reject .shape)
  unless (recs.map (·.name)).eraseDups.length == recs.length do
    throw (.reject .duplicateName)
  pure first

/-- Step 1 post-discovery name checks (`ideas/inductive-admission.md` §1): pairwise distinctness,
freshness in `E`, and `_nested`/quotient reservation for ALL primary families, constructors, and
generated recursors (including omitted `I.rec` and `first.rec_1..N`), plus supplied-recursor
closure against omitted recursor names. -/
def checkStep1IndPost (table : Std.HashMap Name KBinding)
    (types : List Export.InductiveType) (recs : List Export.Recursor)
    (numNested : Nat) : Except Failure Unit := do
  let allNames := allIndBlockNames types numNested
  checkFreshNames table allNames
  unless allNames.all (fun nm => !hasRootName "_nested" nm && !isReservedQuotName nm) do
    throw (.reject .shape)
  let genRecs := genRecNames types numNested
  let suppliedRecNames := recs.map (·.name)
  let omittedRecNames := genRecs.filter fun rn => !suppliedRecNames.contains rn
  unless recs.all (fun r =>
      genRecs.contains r.name &&
      !mentionsAnyName omittedRecNames r.type &&
      r.rules.all (fun rule => !mentionsAnyName omittedRecNames rule.rhs)) do
    throw (.reject .shape)

/-- Step 2.1 (`ideas/inductive-admission.md` §2): peel the first former's `np` shared parameter
binders syntactically (no WHNF), translate in predecessor `E`, strip verified canonical annotation
gadgets (`KGadgets`), and verify the resulting parameter telescope is well-formed in `E`. -/
def extractFirstParams (st : RawState) (first : Export.InductiveType) :
    Except Failure (Array KExpr) := do
  let (paramExprs, _) ← takeForallsDirect first.numParams first.type
  let kg := KGadgets.detect st.table st.kE
  let kParamsList ← translateParamsInE st first.levelParams (some kg) 0 paramExprs.toList
  let kParams := kParamsList.toArray
  unless checkKClosedType st.fuel st.kE st.ka first.levelParams.length
      (kPiTele kParams (.sort .zero)) do
    throw (.reject .shape)
  pure kParams

/-- Step 2.4 (`ideas/inductive-admission.md` §2): every original constructor begins with `np`
literal `Π`s whose written parameter domains resolve, inhabit sorts, and convert to the shared
parameter telescope `P` in predecessor `E` (never `F`). -/
def checkStep2CtorParams (st : RawState) (lps : List Name) (nparams : Nat) (kParams : Array KExpr) :
    List Export.Constructor → Except Failure Unit
  | List.nil => pure ()
  | ctor :: rest => do
    let (cParamExprs, _) ← takeForallsDirect nparams ctor.type
    let cParamsList ← translateParamsInE st lps none 0 cParamExprs.toList
    let cParams := cParamsList.toArray
    if cParams != kParams then
      unless checkKTypeEq st.fuel st.kE st.ka lps.length
          (kPiTele cParams (.sort .zero)) (kPiTele kParams (.sort .zero)) do
        throw (.reject .shape)
    checkStep2CtorParams st lps nparams kParams rest

/-- Step 3 (`ideas/inductive-admission.md` §3): run exact syntactic uniformity (`checkUniform`,
including own-projection and `Nat`/`String` literal dependency checks) on every original
constructor type before any reduction. -/
def checkStep3Uniformity (sortNames lps : List Name) (nparams : Nat)
    (ctors : List Export.Constructor) : Except Failure Unit := do
  unless ctors.all (fun c => checkUniform sortNames lps nparams 0 c.type) do
    throw (.reject .positivity)

/-- Step 4 (`ideas/inductive-admission.md` §4): verify every original constructor's literal outer
`Π` arity (`np + c.numFields`) and written codomain spine `owner.{ps} P indices` with target
indices free of active primary families. -/
def checkStep4CtorShape (sortNames lps : List Name) (nparams : Nat)
    (ty : Export.InductiveType) (cIdx : Nat) (ctor : Export.Constructor) : Bool :=
  ctor.induct == ty.name &&
  ctor.cidx == cIdx &&
  ctor.numParams == nparams &&
  match takeForallsDirect? nparams ctor.type with
  | none => false
  | some (_, ctorRest) =>
    let (cFields, ctorCod) := peelForallsDirect ctorRest
    let (codHd, codArgs) := spineOfExport ctorCod
    cFields.size == ctor.numFields &&
    codHd == .const ty.name (lps.map Export.Level.param) &&
    codArgs.length == nparams + ty.numIndices &&
    paramArgsMatch nparams cFields.size codArgs &&
    !(codArgs.drop nparams).any (hasOcc sortNames)

def checkStep4CtorShapes (sortNames lps : List Name) (nparams : Nat)
    (types : List Export.InductiveType) (ctors : List Export.Constructor) : Except Failure Unit := do
  unless types.all (fun ty =>
      ty.ctors.zipIdx.all fun (cn, cIdx) =>
        match ctors.find? (·.name == cn) with
        | some ctor => checkStep4CtorShape sortNames lps nparams ty cIdx ctor
        | none => false) do
    throw (.reject .shape)

/-- Peel a former type's `nparams` shared parameters (literally for `isFirst`, by full kernel
WHNF + conversion in `E` for later formers), index telescope, and final `Sort l` via the
proved value kernel evaluator (`evalM`, `whnfM`, `convM`, `quoteM`) in predecessor `E`. -/
def whnfPeelFormer (st : RawState) (kg : KGadgets) (ℓ nparams : Nat)
    (vParams : Array Val) (isFirst : Bool) (kTy : KExpr) (eSt : Store) :
    Except Failure (Array KExpr × FLevel × Store) := do
  let some (v0, st0) := evalM st.kE st.ka ℓ st.fuel kTy (VEnv.mk (FLevel.params ℓ) List.nil) eSt
    | throw (.reject .shape)
  let mut vCur := v0
  let mut curCtx : VCtx := VCtx.empty
  let mut sCur := st0
  for p in [:nparams] do
    let some vp := vParams[p]? | throw .internal
    let (dom, ρ, body) ←
      if isFirst then
        match vCur with
        | .pi dom ρ body => pure (dom, ρ, body)
        | _ => throw (.reject .arity)
      else
        match whnfM st.kE st.ka ℓ st.fuel true curCtx vCur sCur with
        | some (.pi dom ρ body, s1) =>
          sCur := s1
          pure (dom, ρ, body)
        | some (_, _) => throw (.reject .arity)
        | none => throw (.decline .unreducedOccurrence)
    if !isFirst then
      let some (vDom, s2) := evalM st.kE st.ka ℓ st.fuel dom ρ sCur | throw (.reject .shape)
      let (eqOk, s3) := convM st.kE st.ka ℓ st.fuel curCtx vDom vp s2
      sCur := s3
      unless eqOk do throw (.reject .shape)
    let some (vNext, s4) := evalM st.kE st.ka ℓ st.fuel body (ρ.push (.neutral (.var p) List.nil)) sCur
      | throw (.reject .shape)
    sCur := s4
    vCur := vNext
    curCtx := curCtx.push vp
  let rec peelIndices : Nat → VCtx → Val → Array KExpr → Store →
      Except Failure (Array KExpr × FLevel × Store)
    | 0, _, _, _, _ => throw (.decline .unreducedOccurrence)
    | fuel + 1, cCtx, v, acc, s =>
      match whnfM st.kE st.ka ℓ st.fuel true cCtx v s with
      | none => throw (.decline .unreducedOccurrence)
      | some (.pi dom ρ body, s1) =>
        match evalM st.kE st.ka ℓ st.fuel dom ρ s1 with
        | none => throw (.reject .shape)
        | some (vDom, s2) =>
          match quoteM st.kE st.ka ℓ st.fuel cCtx vDom s2 with
          | none => throw (.reject .shape)
          | some (kIdxRaw, s3) =>
            match evalM st.kE st.ka ℓ st.fuel body (ρ.push (.neutral (.var cCtx.size) List.nil)) s3 with
            | none => throw (.reject .shape)
            | some (vNext, s4) =>
              peelIndices fuel (cCtx.push vDom) vNext (acc.push (unannotatedK kg kIdxRaw)) s4
      | some (.sort fl, s1) => pure (acc, fl, s1)
      | some (_, _) => throw (.reject .shape)
  peelIndices st.fuel curCtx vCur #[] sCur

/-- Analyze a raw `Export.Decl.inductive` block (ordinary, mutual, interleaved, or nested)
into a `KInductive` + per-constructor `metaOrders` + recursor-name mapping, after Steps 1–4
pre-checks have already validated names, safety, first former params, ctor params in `E`,
uniformity, and constructor shapes. -/
def analyzeRawInductive (st : RawState) (first : Export.InductiveType) (kParams : Array KExpr)
    (types : List Export.InductiveType) (ctors : List Export.Constructor)
    (recs : List Export.Recursor) :
    Except Failure (KInductive × Array (Array (Array Nat)) × List (Name × Sum Nat Nat)) := do
  let lps := first.levelParams
  let nparams := first.numParams
  let sortNames := types.map (·.name)
  let selfPos := st.kE.size
  let selfSorts : List (Name × Nat × Nat) :=
    sortNames.zipIdx.map fun (nm, s) => (nm, selfPos, s)
  let kg := KGadgets.detect st.table st.kE
  -- Evaluate the checked shared parameter telescope once in predecessor `E`, reusing `(pVs, pCtx)`
  -- for both former peeling and ordinary-field sort inference.
  let mut pVs : List Val := []
  let mut pCtx : VCtx := VCtx.empty
  let mut vParams : Array Val := #[]
  let mut inferSt : Store := Store.empty
  for p in [:nparams] do
    let some pty := kParams[p]? | throw .internal
    let some (vpty, st1) := evalM st.kE st.ka lps.length st.fuel pty (VEnv.mk (FLevel.params lps.length) pVs) inferSt
      | throw (.reject .shape)
    inferSt := st1
    pCtx := pCtx.push vpty
    vParams := vParams.push vpty
    pVs := Val.neutral (.var p) List.nil :: pVs
  -- Peel index telescopes and common result sort for each primary former using full kernel WHNF in `E`.
  let mut kIndices : Array (Array KExpr) := #[]
  let mut nindicesArr : Array Nat := #[]
  let mut blockLevel? : Option FLevel := none
  for (ty, s) in types.zipIdx do
    let kTy ← translateExportExpr st lps List.nil false none 0 ty.type
    unless checkKClosedType st.fuel st.kE st.ka lps.length kTy do
      throw (.reject .shape)
    let (kIdxs, fl, stNext) ← whnfPeelFormer st kg lps.length nparams vParams (s == 0) kTy inferSt
    inferSt := stNext
    unless kIdxs.size == ty.numIndices do throw (.reject .arity)
    match blockLevel? with
    | none => blockLevel? := some fl
    | some fl0 =>
      unless kLevelEq lps.length fl fl0 do throw (.reject .shape)
    kIndices := kIndices.push kIdxs
    nindicesArr := nindicesArr.push kIdxs.size
  let some blockLevel := blockLevel? | throw .internal
  -- Syntactic nested replacement (`inductive.rs:2421-2480`), syntactic constructor telescope peeling
  -- (`inductive.rs:1206-1266`), and field positivity (`inductive.rs:226-265`).
  let mut auxQueue : Array AuxKey := #[]
  let mut rawShapes : Array (Array RawCtorShape) := #[]
  let mut computedIsRec : Bool := false
  let mut computedIsReflexive : Bool := false
  for (ty, s) in types.zipIdx do
    let mut sShapes : Array RawCtorShape := #[]
    for cname in ty.ctors do
      let some ctor := ctors.find? (·.name == cname) | throw (.reject .shape)
      let (ctorTyRepl, qAfter) ←
        (replaceNestedExpr st lps sortNames selfSorts selfPos nparams nindicesArr 0 ctor.type).run auxQueue
      auxQueue := qAfter
      let (_, ctorRestOrig) ← takeForallsDirect nparams ctor.type
      let (_, ctorRestRepl) ← takeForallsDirect nparams ctorTyRepl
      let (fieldExprsOrig, _) := peelForallsDirect ctorRestOrig
      let (fieldExprsRepl, ctorCod) := peelForallsDirect ctorRestRepl
      unless ctor.numFields == fieldExprsRepl.size do throw (.reject .shape)
      let mut ords : Array RawOrdField := #[]
      let mut recs : Array RawRecField := #[]
      for leanPos in [:fieldExprsRepl.size] do
        let some fExprOrig := fieldExprsOrig[leanPos]? | throw .internal
        let some fExprRepl := fieldExprsRepl[leanPos]? | throw .internal
        if mentionsAnyNameOrNested sortNames fExprRepl then
          computedIsRec := true
          match fExprRepl with
          | .forallE _ _ => computedIsReflexive := true
          | _ => pure ()
        if !mentionsAnyNameOrNested sortNames fExprRepl then
          ords := ords.push { leanPos, type := fExprOrig }
        else
          let (binders, fCod) ← peelForallsWhnf st.defs st.fuel st.fuel fExprRepl
          if binders.any (mentionsAnyNameOrNested sortNames) then throw (.reject .positivity)
          if !mentionsAnyNameOrNested sortNames fCod then
            let cleanTy := binders.foldr Export.Expr.forallE fCod
            ords := ords.push { leanPos, type := cleanTy }
          else
            let (hd, args) := spineOfExport fCod
            match hd with
            | .const nm us =>
              match sortNames.idxOf? nm with
              | some targetSort =>
                if !levelArgsMatch lps us then throw (.reject .positivity)
                if !paramArgsMatch nparams (leanPos + binders.size) args then
                  throw (.reject .positivity)
                let expectedTargetNi := nindicesArr[targetSort]?.getD 0
                if args.length != nparams + expectedTargetNi then
                  throw (.reject .arity)
                let recIdxs := (args.drop nparams).toArray
                if recIdxs.any (mentionsAnyNameOrNested sortNames) then throw (.reject .positivity)
                recs := recs.push { leanPos, binders, target := .inl targetSort, indices := recIdxs }
              | none =>
                match parseAuxPlaceholder? nm with
                | some auxIdx =>
                  let some key := auxQueue[auxIdx]? | throw .internal
                  let some (KEntry.inductive kIa) := st.kE[key.containerPos]? | throw .internal
                  let some cIdxTele := kIa.indices[key.sort]? | throw .internal
                  if !levelArgsMatch lps us then throw (.reject .positivity)
                  if !paramArgsMatch nparams (leanPos + binders.size) args then
                    throw (.reject .positivity)
                  if args.length != nparams + cIdxTele.size then
                    throw (.reject .arity)
                  let cIdxExprs := (args.drop nparams).toArray
                  if cIdxExprs.any (mentionsAnyNameOrNested sortNames) then throw (.reject .positivity)
                  recs := recs.push { leanPos, binders, target := .inr auxIdx, indices := cIdxExprs }
                | none => throw (.reject .positivity)
            | _ => throw (.reject .positivity)
      -- Check constructor return type syntactically (no β/δ/ζ, `inductive.rs:1256-1266`).
      let (codHd, codArgs) := spineOfExport ctorCod
      match codHd with
      | .const nm us =>
        if sortNames.idxOf? nm != some s then throw (.reject .shape)
        if !levelArgsMatch lps us then throw (.reject .shape)
        if !paramArgsMatch nparams fieldExprsRepl.size codArgs then throw (.reject .shape)
        let expectedNi := nindicesArr[s]?.getD 0
        if codArgs.length != nparams + expectedNi then throw (.reject .arity)
        let resIdxs := (codArgs.drop nparams).toArray
        if resIdxs.any (mentionsAnyNameOrNested sortNames) then throw (.reject .positivity)
        sShapes := sShapes.push { ords, recs, resultIndices := resIdxs }
      | _ => throw (.reject .shape)
    rawShapes := rawShapes.push sShapes
  -- BFS process `auxQueue` to build `KAuxSort`s (handles nested-of-nested, mutual containers,
  -- and interleaved container fields in Lean source order!)
  let mut auxSorts : Array KAuxSort := #[]
  let mut auxCursor := 0
  let mut bfsFuel := 256
  while auxCursor < auxQueue.size do
    if bfsFuel == 0 then throw (.decline .nestedLimit)
    bfsFuel := bfsFuel - 1
    let some key := auxQueue[auxCursor]? | throw .internal
    auxCursor := auxCursor + 1
    let some (KEntry.inductive kIa) := st.kE[key.containerPos]? | throw .internal
    let some idxTeleA := kIa.indices[key.sort]? | throw .internal
    let some ctorsA := kIa.ctors[key.sort]? | throw .internal
    let some sOrdersA := st.ctorOrders.get? (key.containerPos, key.sort) | throw (.reject .shape)
    let mut auxCtors : Array KAuxCtor := #[]
    for (kcA, cA) in ctorsA.zipIdx do
      let nfA := kcA.ordinary.size
      let nrA := kcA.recursive.size
      let nTot := nfA + nrA
      let some moA := sOrdersA[cA]? | throw (.reject .shape)
      let some (toMetaA, _) := orderMapsArr? moA nTot | throw .internal
      let mut ihFieldPos : Array Nat := #[]
      let mut ihTele : Array (Array KExpr) := #[]
      let mut ihTarget : Array (Sum Nat Nat) := #[]
      let mut ihIndices : Array (Array KExpr) := #[]
      -- Inspect container constructor fields in Lean source order `o = 0 .. nTot - 1`,
      -- working in `ctxF = kI.params ++ auxFieldTele` (length `nparams + nTot`).
      let psSub := key.params.map (·.lift 0 nTot)
      for o in [:nTot] do
        let some m := toMetaA[o]? | throw .internal
        if m < nfA then
          let some fd := kcA.ordinary[m]? | throw .internal
          let fdsSub := Array.ofFn fun j : Fin m => KExpr.bvar (nTot - 1 - j.val)
          let specTy := fd.type.instSubst key.levels (psSub ++ fdsSub) 0
          if !kExprNoOcc selfPos specTy then
            computedIsRec := true
            match specTy with
            | .forallE _ _ => computedIsReflexive := true
            | _ => pure ()
          let (fTele, ihCod) ← peelKForalls st.kE lps.length st.fuel st.fuel (nparams + nTot) specTy
          if !kExprNoOcc selfPos ihCod then
            -- Must be a positive occurrence: either primary `selfPos` or another container!
            if fTele.any (fun t => !kExprNoOcc selfPos t) then
              throw (.reject .positivity)
            match asIndHeadApp st.kE ihCod with
            | some (p', s', fls', ps', is') =>
              if p' == selfPos then
                -- Primary sort target `.inl s'`!
                if fls' != FLevel.params lps.length then throw (.reject .positivity)
                if ps' != kBlockVars (nTot + fTele.size) nparams then throw (.reject .positivity)
                if is'.any (fun t => !kExprNoOcc selfPos t) then throw (.reject .positivity)
                ihFieldPos := ihFieldPos.push m
                ihTele := ihTele.push fTele
                ihTarget := ihTarget.push (.inl s')
                ihIndices := ihIndices.push is'
              else
                -- Nested-of-nested container! Lower `ps'` from depth `nparams + nTot + fTele.size` to `nparams`!
                let some loweredPs := kExprArrLower (nTot + fTele.size) 0 ps'
                  | throw (.reject .positivity)
                if is'.any (fun t => !kExprNoOcc selfPos t) then throw (.reject .positivity)
                let (a', q') ← findOrEnqueueAuxGroup st.kE auxQueue
                  { containerPos := p', sort := s', levels := fls', params := loweredPs }
                auxQueue := q'
                ihFieldPos := ihFieldPos.push m
                ihTele := ihTele.push fTele
                ihTarget := ihTarget.push (.inr a')
                ihIndices := ihIndices.push is'
            | none => throw (.reject .positivity)
        else
          let r := m - nfA
          let some krfA := kcA.recursive[r]? | throw .internal
          computedIsRec := true
          if !krfA.tele.isEmpty then computedIsReflexive := true
          let fdsSub := kBlockVars nrA nfA
          let mut specTele : Array KExpr := #[]
          for j in [:krfA.tele.size] do
            let some tj := krfA.tele[j]? | throw .internal
            specTele := specTele.push (tj.instSubst key.levels (psSub ++ fdsSub) j)
          let specIdxs := krfA.indices.map fun ix =>
            ix.instSubst key.levels (psSub ++ fdsSub) krfA.tele.size
          let targetKey ← match krfA.target with
            | .inl s' =>
              pure { containerPos := key.containerPos, sort := s',
                     levels := key.levels, params := key.params : AuxKey }
            | .inr aInner =>
              match kIa.auxSorts[aInner]? with
              | some kauxInner =>
                pure {
                  containerPos := kauxInner.containerPos
                  sort := kauxInner.sort
                  levels := kauxInner.levels.map (FLevel.inst key.levels)
                  params := kauxInner.params.map (·.instSubst key.levels key.params 0)
                  : AuxKey
                }
              | none => throw .internal
          let (a', q') ← findOrEnqueueAuxGroup st.kE auxQueue targetKey
          auxQueue := q'
          ihFieldPos := ihFieldPos.push m
          ihTele := ihTele.push specTele
          ihTarget := ihTarget.push (.inr a')
          ihIndices := ihIndices.push specIdxs
      auxCtors := auxCtors.push {
        ctorNfields := nfA
        ctorNrecFields := nrA
        ihFieldPos
        ihTarget
        ihTele
        ihIndices
      }
    auxSorts := auxSorts.push {
      containerPos := key.containerPos
      sort := key.sort
      nindices := idxTeleA.size
      levels := key.levels
      params := key.params
      ctors := auxCtors
    }
  -- Verify `isRec` / `isReflexive` metadata against the computed values (`inductive.rs:525`).
  unless first.isRec == computedIsRec && first.isReflexive == computedIsReflexive do
    throw (.reject .shape)
  -- Build primary `KCtor`s and `metaOrders` (reusing `pVs`, `pCtx`, `inferSt` from above).
  let mut kCtors : Array (Array KCtor) := #[]
  let mut metaOrders : Array (Array (Array Nat)) := #[]
  for s in [:rawShapes.size] do
    let some sShapes := rawShapes[s]? | throw .internal
    let mut sCtors : Array KCtor := #[]
    let mut sOrders : Array (Array Nat) := #[]
    for shape in sShapes do
      let nf := shape.ords.size
      let nr := shape.recs.size
      let mo := shape.ords.map (·.leanPos) ++ shape.recs.map (·.leanPos)
      -- Translate ordinary fields and infer each field's universe level
      let mut ordFields : Array KField := #[]
      let mut fVs := pVs
      let mut fCtx := pCtx
      for f in [:nf] do
        let some ofd := shape.ords[f]? | throw .internal
        let bmap := mkFieldBVarMap shape.ords nparams ofd.leanPos f
        let kty ← translateExportExpr st lps List.nil true (some bmap) 0 ofd.type
        let (u, st1) ← inferFieldSort st.kE st.ka lps.length st.fuel fCtx fVs kty inferSt
        inferSt := st1
        let some (vfTy, st2) := evalM st.kE st.ka lps.length st.fuel kty
            (VEnv.mk (FLevel.params lps.length) fVs) inferSt
          | throw (.reject .shape)
        inferSt := st2
        fCtx := fCtx.push vfTy
        fVs := Val.neutral (.var (nparams + f)) List.nil :: fVs
        ordFields := ordFields.push { type := kty, level := u }
      -- Translate recursive fields
      let mut recFields : Array KRecField := #[]
      for rf in shape.recs do
        let bmap := mkFieldBVarMap shape.ords nparams rf.leanPos nf
        let mut rfTele : Array KExpr := #[]
        for j in [:rf.binders.size] do
          let some bExpr := rf.binders[j]? | throw .internal
          let kb ← translateExportExpr st lps List.nil true (some bmap) j bExpr
          rfTele := rfTele.push kb
        let mut rfIdxs : Array KExpr := #[]
        for idxExpr in rf.indices do
          let ki ← translateExportExpr st lps List.nil true (some bmap) rf.binders.size idxExpr
          rfIdxs := rfIdxs.push ki
        recFields := recFields.push { tele := rfTele, target := rf.target, indices := rfIdxs }
      -- Translate result target indices
      let resMap := mkFieldBVarMap shape.ords nparams (nf + nr) nf
      let mut resIdxs : Array KExpr := #[]
      for idxExpr in shape.resultIndices do
        let ki ← translateExportExpr st lps List.nil true (some resMap) 0 idxExpr
        resIdxs := resIdxs.push ki
      sCtors := sCtors.push { ordinary := ordFields, recursive := recFields, targetIndices := resIdxs }
      sOrders := sOrders.push mo
    kCtors := kCtors.push sCtors
    metaOrders := metaOrders.push sOrders
  let kI : KInductive := {
    nlevels := lps.length
    params := kParams
    indices := kIndices
    level := blockLevel
    ctors := kCtors
    auxSorts := auxSorts
  }
  -- Build expected recursor name map: primary `T_s.rec` → `.inl s`, aux `T_0.rec_{a+1}` → `.inr a`
  let expectedRecs : List (Name × Sum Nat Nat) :=
    (sortNames.zipIdx.map fun (nm, s) => (Name.str nm "rec", Sum.inl s)) ++
    ((List.range auxSorts.size).map fun a => (Name.str first.name s!"rec_{a + 1}", Sum.inr a))
  let mut boundRecs : List (Name × Sum Nat Nat) := []
  for r in recs do
    match expectedRecs.find? (·.1 == r.name) with
    | some pair => boundRecs := boundRecs ++ [pair]
    | none => throw (.reject .shape)
  pure (kI, metaOrders, boundRecs)

/-! ### Verified literal and arithmetic acceleration tracking (`Nat`, `Bool`, `String`) -/

/-- Check that `nm` is bound in `table` to constructor `(pos, sort, ctorIdx)`, optionally
requiring the identity field permutation of length `k`. -/
def hasCtorAt (table : Std.HashMap Name KBinding) (nm : Name)
    (pos sort ctorIdx : Nat) (idOrder? : Option Nat := none) : Bool :=
  match table.get? nm with
  | some (.ctor p s c mo) =>
    p == pos && s == sort && c == ctorIdx &&
      match idOrder? with
      | some k => isIdentityOrderArr mo k
      | none => true
  | _ => false

/-- Attempt to activate verified `String` literal acceleration by resolving every package
component (`Nat`, `Nat.zero`, `Nat.succ`, `List`, `List.nil`, `List.cons`, `Char`,
`Char.ofNat`, `String`, `String.ofList`) directly through `st.table`, carrying `String`'s
exact `(strPos, strSort)` binding through `verifyStrAccel`. -/
def tryActivateStrAccel (st : RawState) : RawState :=
  match st.ka.strPos? with
  | some _ => st
  | none =>
    match st.table.get? ``String.ofList, st.table.get? ``String,
          st.table.get? ``Char.ofNat, st.table.get? ``Char,
          st.table.get? ``List, st.table.get? ``Nat with
    | some (.const stringOfListPos 0), some (.ind strPos strSort),
      some (.const charOfNatPos 0), some (.ind charPos 0),
      some (.ind listPos 0), some (.ind natPos 0) =>
      if hasCtorAt st.table ``Nat.zero natPos 0 0 (some 0) &&
         hasCtorAt st.table ``Nat.succ natPos 0 1 (some 1) &&
         hasCtorAt st.table ``List.nil listPos 0 0 (some 0) &&
         hasCtorAt st.table ``List.cons listPos 0 1 (some 2) &&
         verifyStrAccel st.fuel st.kE st.ka natPos listPos charPos
           charOfNatPos stringOfListPos strPos strSort then
        let sa' : KStrAccel :=
          ⟨⟨natPos, listPos, charPos, charOfNatPos, stringOfListPos⟩,
           .ind strPos strSort #[] #[] #[]⟩
        { st with ka := { st.ka with strPos? := some sa' } }
      else st
    | _, _, _, _, _, _ => st

/-- Verified acceleration update after admitting an inductive block at `pos`.
Resolves the required named constructors (`Nat.zero`/`Nat.succ`, `Bool.false`/`Bool.true`)
through `st.table` and requires sort `0`, never overwriting an already-bound slot. -/
def updateIndAccelMeta (st : RawState) (name : Name) (pos s : Nat) : RawState :=
  let st1 :=
    if name == ``Nat && s == 0 then
      match st.ka.natPos?, st.kE[pos]?, st.table.get? ``Nat with
      | none, some (.inductive kI), some (.ind p0 0) =>
        if p0 == pos && isNatShape kI &&
           hasCtorAt st.table ``Nat.zero pos 0 0 (some 0) &&
           hasCtorAt st.table ``Nat.succ pos 0 1 (some 1) then
          { st with ka := { st.ka with natPos? := some pos } }
        else st
      | _, _, _ => st
    else if name == ``Bool && s == 0 then
      match st.ka.boolPos?, st.kE[pos]?, st.table.get? ``Bool with
      | none, some (.inductive kI), some (.ind p0 0) =>
        if p0 == pos && isBoolShape kI &&
           hasCtorAt st.table ``Bool.false pos 0 0 (some 0) &&
           hasCtorAt st.table ``Bool.true pos 0 1 (some 0) then
          { st with ka := { st.ka with boolPos? := some pos } }
        else st
      | _, _, _ => st
    else st
  tryActivateStrAccel st1

def updateIndAccelMetaList (st : RawState) (pos : Nat) :
    Nat → List Export.InductiveType → RawState
  | _, List.nil => st
  | s, ty :: rest => updateIndAccelMetaList (updateIndAccelMeta st ty.name pos s) pos (s + 1) rest

/-- Verified acceleration update after admitting a safe definition at `pos`.
Every accelerated `Nat` operation is only activated if its defining equations pass
`AccelVerify.verifyNat*` in `(st.kE, st.ka)`; otherwise the slot stays `none` and the kernel
falls back to unfolding the actual definition. -/
def updateDefAccelMeta (st : RawState) (name : Name) (pos : Nat) : RawState :=
  let st1 :=
    if name == ``Nat.add then
      match st.ka.natPos? with
      | some p =>
        if verifyNatAdd st.fuel st.kE st.ka p pos then
          { st with ka := { st.ka with addPos? := some pos } }
        else st
      | none => st
    else if name == ``Nat.sub then
      match st.ka.natPos?, st.table.get? ``Nat.pred with
      | some p, some (.const predPos 0) =>
        if verifyNatSub st.fuel st.kE st.ka p predPos pos then
          { st with ka := { st.ka with subPos? := some pos } }
        else st
      | _, _ => st
    else if name == ``Nat.mul then
      match st.ka.natPos?, st.ka.addPos? with
      | some p, some addPos =>
        if verifyNatMul st.fuel st.kE st.ka p addPos pos then
          { st with ka := { st.ka with mulPos? := some pos } }
        else st
      | _, _ => st
    else if name == ``Nat.pow then
      match st.ka.natPos?, st.ka.mulPos? with
      | some p, some mulPos =>
        if verifyNatPow st.fuel st.kE st.ka p mulPos pos then
          { st with ka := { st.ka with powPos? := some pos } }
        else st
      | _, _ => st
    else if name == ``Nat.beq then
      match st.ka.natPos?, st.ka.boolPos? with
      | some p, some b =>
        if verifyNatBeq st.fuel st.kE st.ka p b pos then
          { st with ka := { st.ka with beqPos? := some pos } }
        else st
      | _, _ => st
    else if name == ``Nat.ble then
      match st.ka.natPos?, st.ka.boolPos? with
      | some p, some b =>
        if verifyNatBle st.fuel st.kE st.ka p b pos then
          { st with ka := { st.ka with blePos? := some pos } }
        else st
      | _, _ => st
    else if name == ``Nat.shiftLeft then
      match st.ka.natPos?, st.ka.mulPos? with
      | some p, some mulPos =>
        if verifyNatShiftLeft st.fuel st.kE st.ka p mulPos pos then
          { st with ka := { st.ka with shlPos? := some pos } }
        else st
      | _, _ => st
    else st
  tryActivateStrAccel st1

/-! ### Post-admission type & block-shape certification for `.inductive` and `.quot` -/

def insertIndTypeBindings (table : Std.HashMap Name KBinding)
    (pos : Nat) (types : List Export.InductiveType) : Std.HashMap Name KBinding :=
  types.zipIdx.foldl (fun t (ty, s) => t.insert ty.name (.ind pos s)) table

def insertIndTypeCtorTable (table : Std.HashMap Name KBinding)
    (pos : Nat) (types : List Export.InductiveType)
    (metaOrders : Array (Array (Array Nat))) : Std.HashMap Name KBinding :=
  types.zipIdx.foldl (fun t (ty, s) =>
    let t := t.insert ty.name (.ind pos s)
    let sOrders := metaOrders[s]?.getD #[]
    ty.ctors.zipIdx.foldl (fun t' (cn, c) =>
      t'.insert cn (.ctor pos s c (sOrders[c]?.getD #[]))) t) table

def insertIndBindings (table : Std.HashMap Name KBinding)
    (ctorOrders : Std.HashMap (Nat × Nat) (Array (Array Nat)))
    (ctorNames : Std.HashMap (Nat × Nat) (Array Name))
    (pos : Nat) (types : List Export.InductiveType)
    (metaOrders : Array (Array (Array Nat)))
    (boundRecs : List (Name × Sum Nat Nat)) :
    Std.HashMap Name KBinding ×
    Std.HashMap (Nat × Nat) (Array (Array Nat)) ×
    Std.HashMap (Nat × Nat) (Array Name) :=
  let t1 := insertIndTypeCtorTable table pos types metaOrders
  let (co1, cn1) := types.zipIdx.foldl (fun (co, cn) (ty, s) =>
    (co.insert (pos, s) (metaOrders[s]?.getD #[]),
     cn.insert (pos, s) ty.ctors.toArray)) (ctorOrders, ctorNames)
  let t2 := boundRecs.foldl (fun t (rn, sNat) => t.insert rn (.recr pos sNat metaOrders)) t1
  (t2, co1, cn1)

/-- Pin constructor names of one sort `s` in order against `st'.table`, `kI`, and `ctors`,
including bijectivity of each stored field permutation `mo`. -/
def checkSortCtorNamesPost (st' : RawState) (pos s : Nat) (kI : KInductive)
    (ctors : List Export.Constructor) : Nat → List Name → Except Failure Unit
  | _, List.nil => pure ()
  | c, cn :: rest => do
    match st'.table.get? cn with
    | some (.ctor pos' s' c' mo) =>
      unless pos' == pos && s' == s && c' == c do throw (.reject .shape)
      let some kc := (kI.ctors[s]?).bind (·[c]?) | throw (.reject .shape)
      unless (orderMapsArr? mo (kc.ordinary.size + kc.recursive.size)).isSome do
        throw (.reject .shape)
    | _ => throw (.reject .shape)
    unless (ctors.find? (·.name == cn)).isSome do throw (.reject .shape)
    checkSortCtorNamesPost st' pos s kI ctors (c + 1) rest

/-- Pin sort counts, parameter count, index counts, constructor counts, and exact
constructor identities/order of the admitted block `kI` against the submitted `types`/`ctors`. -/
def checkIndShapeRowsPost (st' : RawState) (pos : Nat) (kI : KInductive)
    (ctors : List Export.Constructor) : Nat → List Export.InductiveType → Except Failure Unit
  | _, List.nil => pure ()
  | s, ty :: rest => do
    unless kI.params.size == ty.numParams do throw (.reject .shape)
    unless (kI.indices[s]?).map Array.size == some ty.numIndices do throw (.reject .shape)
    unless (kI.ctors[s]?).map Array.size == some ty.ctors.length do throw (.reject .shape)
    unless kI.auxSorts.size == ty.numNested do throw (.reject .shape)
    match st'.table.get? ty.name with
    | some (.ind pos' s') =>
      unless pos' == pos && s' == s do throw (.reject .shape)
    | _ => throw (.reject .shape)
    checkSortCtorNamesPost st' pos s kI ctors 0 ty.ctors
    checkIndShapeRowsPost st' pos kI ctors (s + 1) rest

def checkBoundRecsValid (st' : RawState) (pos : Nat) (kI : KInductive) :
    List (Name × Sum Nat Nat) → Except Failure Unit
  | List.nil => pure ()
  | (rn, sNat) :: rest => do
    match st'.table.get? rn with
    | some (.recr pos' sNat' _) =>
      unless pos' == pos && sNat' == sNat do throw (.reject .shape)
    | _ => throw (.reject .shape)
    let validSort : Bool := match sNat with
      | .inl s => decide (s < kI.indices.size)
      | .inr a => decide (a < kI.auxSorts.size)
    unless validSort do throw (.reject .shape)
    checkBoundRecsValid st' pos kI rest

def checkIndShapePost (st' : RawState) (pos : Nat) (kI : KInductive)
    (first : Export.InductiveType) (kParams : Array KExpr)
    (types : List Export.InductiveType) (ctors : List Export.Constructor)
    (recs : List Export.Recursor) (boundRecs : List (Name × Sum Nat Nat)) : Except Failure Unit := do
  unless kI.nlevels == first.levelParams.length && kI.params == kParams do
    throw (.reject .shape)
  unless kI.indices.size == types.length && kI.ctors.size == types.length do
    throw (.reject .shape)
  unless ctors.length == (types.map (·.ctors.length)).sum do
    throw (.reject .shape)
  unless boundRecs.map Prod.fst == recs.map (·.name) && recs.length ≤ kI.motiveCount do
    throw (.reject .shape)
  checkIndShapeRowsPost st' pos kI ctors 0 types
  checkBoundRecsValid st' pos kI boundRecs

/-- Certify that every submitted inductive type `ty.type` in `types` translates in predecessor `E`
(`st`) to a well-formed closed type convertible in `E` to `Π P I_s, Sort L` (`kI`), and is
inhabited by `.head (.ind pos s (FLevel.params nlevels))` in staged `st'` (`noIotaFrom = pos`). -/
def checkIndTypesPost (st st' : RawState) (pos : Nat) (kI : KInductive) :
    Nat → List Export.InductiveType → Except Failure Unit
  | _, List.nil => pure ()
  | s, ty :: rest => do
    if ty.isUnsafe then throw (.decline .unsafe)
    unless ty.levelParams.length == kI.nlevels do throw (.reject .shape)
    let some kIdxs := kI.indices[s]? | throw (.reject .shape)
    let kty ← translateExportExpr st ty.levelParams List.nil false none 0 ty.type
    let expectedTy := kPiTele kI.params (kPiTele kIdxs (.sort kI.level))
    unless checkKTypeEq st.fuel st.kE st.ka kI.nlevels kty expectedTy do
      throw (.reject .shape)
    unless checkKTermTypeStore st'.fuel st'.kE st'.ka kI.nlevels
        (.head (.ind pos s (FLevel.params kI.nlevels))) kty (Store.staged pos) do
      throw (.reject .shape)
    checkIndTypesPost st st' pos kI (s + 1) rest

/-- Certify that every submitted constructor `ctor.type` in `ctors` translates in `stTypes`
(predecessor + block inductive types only — no block constructors, recursors, or own projections!)
to a closed type inhabited by the bound constructor term `ctor.name.{levelParams}` in staged `st'`
(`noIotaFrom = pos`, disabling all new ι, K, projection, and structure-η reductions). -/
def checkIndCtorsPost (stTypes st' : RawState) (pos nlevels : Nat) :
    List Export.Constructor → Except Failure Unit
  | List.nil => pure ()
  | ctor :: rest => do
    unless ctor.levelParams.length == nlevels do throw (.reject .shape)
    match st'.table.get? ctor.name with
    | some (.ctor pos' _ _ _) =>
      unless pos' == pos do throw (.reject .shape)
    | _ => throw (.reject .shape)
    let kcty ← translateExportExpr stTypes ctor.levelParams List.nil false none 0 ctor.type
    let kcTerm ← translateExportExpr st' ctor.levelParams List.nil false none 0
      (.const ctor.name (ctor.levelParams.map .param))
    unless checkKTermTypeStore st'.fuel st'.kE st'.ka nlevels kcTerm kcty (Store.staged pos) do
      throw (.reject .shape)
    checkIndCtorsPost stTypes st' pos nlevels rest

/-- Build the kernel's expected computation-rule RHS for recursor `(pos, sNat)` on constructor `c`,
given precomputed `outerTys` from `buildPermRecrOuterTys`:
`fun params motives minors fields => krTerm params motives minors targetIndices ctorApp`.
Evaluates in `st'` by the kernel's own ι-reduction to the canonical/permuted minor application. -/
def buildExpectedRecRuleRhsWithOuter (st' : RawState) (kI : KInductive)
    (outerTys : Array KExpr) (sNat : Sum Nat Nat) (c : Nat)
    (fls : Array FLevel) (metaOrders : Array (Array (Array Nat)))
    (krTerm : KExpr) (recLps : List Name) (ctorName : Name) : Except Failure KExpr := do
  let np := kI.params.size
  let nm := kI.motiveCount
  let nmin := kI.minorCount
  let mi := kI.minorIdx sNat c
  let prefixTys := outerTys.extract 0 (np + nm + nmin)
  let some minorTy := outerTys[np + nm + mi]? | throw .internal
  let (k, targetIndices, ctorApp) ← match sNat with
    | .inl s₀ => do
      let some kc := kI.ctors[s₀]?.bind (·[c]?) | throw .internal
      let nf := kc.ordinary.size
      let nr := kc.recursive.size
      let k := nf + nr
      let some mo := metaOrders[s₀]?.bind (·[c]?) | throw (.reject .shape)
      let some (_, toLean) := orderMapsArr? mo k | throw .internal
      let psVars := kBlockVars (nm + nmin + k) np
      let ordVars ← (Array.ofFn fun f : Fin nf => f).mapM fun f => do
        let some lp := toLean[f.val]? | throw .internal
        pure (KExpr.bvar (k - 1 - lp))
      let targetIndices := kc.targetIndices.map (·.instSubst fls (psVars ++ ordVars) 0)
      let blockLps := if kI.largeElim then recLps.drop 1 else recLps
      let kcTerm ← translateExportExpr st' recLps List.nil false none 0
        (.const ctorName (blockLps.map .param))
      let ctorApp := kApps kcTerm (psVars ++ kBlockVars 0 k)
      pure (k, targetIndices, ctorApp)
    | .inr a => do
      let some kaux := kI.auxSorts[a]? | throw .internal
      let some (.inductive kIa) := st'.kE[kaux.containerPos]? | throw .internal
      let some kcA := kIa.ctors[kaux.sort]?.bind (·[c]?) | throw .internal
      let nfA := kcA.ordinary.size
      let nrA := kcA.recursive.size
      let k := nfA + nrA
      let some sOrdersA := st'.ctorOrders.get? (kaux.containerPos, kaux.sort) | throw (.reject .shape)
      let some moA := sOrdersA[c]? | throw (.reject .shape)
      let some (_, toLeanA) := orderMapsArr? moA k | throw .internal
      let psVars := kBlockVars (nm + nmin + k) np
      let cLs := kaux.levels.map (·.inst fls)
      let cPs := kaux.params.map (·.instSubst fls psVars 0)
      let ordVarsA ← (Array.ofFn fun f : Fin nfA => f).mapM fun f => do
        let some lp := toLeanA[f.val]? | throw .internal
        pure (KExpr.bvar (k - 1 - lp))
      let targetIndices := kcA.targetIndices.map (·.instSubst cLs (cPs ++ ordVarsA) 0)
      let kcTerm ← if isIdentityOrderArr moA k then
          pure (.head (.ctor kaux.containerPos kaux.sort c cLs))
        else
          buildPermCtorWrapper kIa kaux.containerPos kaux.sort c cLs moA
      let ctorApp := kApps kcTerm (cPs ++ kBlockVars 0 k)
      pure (k, targetIndices, ctorApp)
  let (rawFieldTys, _) ← peelPiK k minorTy
  let fieldTys := rawFieldTys.mapIdx fun j ty => ty.lift j (nmin - mi)
  let psVars := kBlockVars (nm + nmin + k) np
  let msVars := kBlockVars (nmin + k) nm
  let minVars := kBlockVars k nmin
  let recApp := match krTerm with
    | .head (.recr p s ls l) =>
      .recr p s ls l psVars msVars minVars targetIndices ctorApp
    | _ =>
      kApps krTerm (psVars ++ msVars ++ minVars ++ targetIndices ++ #[ctorApp])
  pure (kLamTele (prefixTys ++ fieldTys) recApp)

/-- Build the kernel's expected computation-rule RHS for recursor `(pos, sNat)` on constructor `c`. -/
def buildExpectedRecRuleRhs (st' : RawState) (pos : Nat) (kI : KInductive)
    (expectedNl : Nat) (sNat : Sum Nat Nat) (c : Nat)
    (fls : Array FLevel) (fl : FLevel) (metaOrders : Array (Array (Array Nat)))
    (krTerm : KExpr) (recLps : List Name) (ctorName : Name) : Except Failure KExpr := do
  let (outerTys, _) ← buildPermRecrOuterTys st'.kE st'.ctorOrders kI expectedNl pos sNat fls fl metaOrders
  buildExpectedRecRuleRhsWithOuter st' kI outerTys sNat c fls metaOrders krTerm recLps ctorName

/-- Certify every computation rule of an exported recursor against the kernel's generated rule:
exact constructor name, exact field count, well-typed translated RHS in `st'`, and definitional
equality with the kernel's ι-reduction RHS (`fun params motives minors fields => redex`) via
`checkKTermEqStore`, sharing one `Store` across all rules of the recursor so prefix binder
inference/conversion is cached across constructors.
Note: because the reference term is the redex itself, a supplied rule returning its own redex
(instead of its reduced body) passes this check by reflexivity; this is harmless in the Lean
kernel, which always computes with its own canonical ι-rules rather than exported rule RHSs. -/
def checkIndRecRulesPost (st' : RawState) (kI : KInductive)
    (expectedNl : Nat) (outerTys : Array KExpr) (sNat : Sum Nat Nat)
    (fls : Array FLevel) (metaOrders : Array (Array (Array Nat)))
    (krTerm : KExpr) (recLps : List Name) (expectedCtors : Array (Name × Nat)) :
    Nat → Store → List Export.RecursorRule → Except Failure Unit
  | c, _, List.nil =>
    if c == expectedCtors.size then pure () else throw (.reject .shape)
  | c, stStore, rule :: rest => do
    let some (expCtor, expNfields) := expectedCtors[c]? | throw (.reject .shape)
    unless rule.ctor == expCtor do throw (.reject .shape)
    unless rule.nfields == expNfields do throw (.reject .arity)
    let krhs ← translateExportExpr st' recLps List.nil false none 0 rule.rhs
    let expectedRhs ← buildExpectedRecRuleRhsWithOuter st' kI outerTys sNat c fls metaOrders
      krTerm recLps expCtor
    let (eqOk, stStore') := checkKTermEqStore st'.fuel st'.kE st'.ka expectedNl krhs expectedRhs stStore
    unless eqOk do
      throw (.reject .shape)
    checkIndRecRulesPost st' kI expectedNl outerTys sNat fls metaOrders krTerm recLps
      expectedCtors (c + 1) stStore' rest

/-- Expected `(numIndices, #[(ctorName, nfields), ...])` for recursor sort `sNat` of block `kI`. -/
def expectedRecSpec (st' : RawState) (kI : KInductive) (types : List Export.InductiveType) :
    Sum Nat Nat → Except Failure (Nat × Array (Name × Nat))
  | .inl s₀ => do
    let some ty := types[s₀]? | throw (.reject .shape)
    let some idxTele := kI.indices[s₀]? | throw (.reject .shape)
    let some cs := kI.ctors[s₀]? | throw (.reject .shape)
    let pairs ← ty.ctors.toArray.mapIdxM fun c cn => do
      let some kc := cs[c]? | throw (.reject .shape)
      pure (cn, kc.ordinary.size + kc.recursive.size)
    pure (idxTele.size, pairs)
  | .inr a => do
    let some kaux := kI.auxSorts[a]? | throw (.reject .shape)
    let some cNames := st'.ctorNames.get? (kaux.containerPos, kaux.sort) | throw (.reject .shape)
    unless cNames.size == kaux.ctors.size do throw (.reject .shape)
    let pairs ← cNames.mapIdxM fun c cn => do
      let some kac := kaux.ctors[c]? | throw (.reject .shape)
      pure (cn, kac.ctorNfields + kac.ctorNrecFields)
    pure (kaux.nindices, pairs)

/-- Certify that every exported recursor `recDecl` in `recs` is safe, has valid universe arity
and metadata (`all`, `numParams`, `numIndices`, `numMotives`, `numMinors`, `k`), translates its
submitted `recDecl.type` in `stTypesCtors` (predecessor + block types + block constructors, no
recursors or own projections), matches the kernel's recursor (or permutation wrapper) via
`checkKTermType`, and has computation rules definitionally equal to the kernel's ι-rules. -/
def checkIndRecsPost (stTypesCtors st' : RawState) (pos : Nat) (kI : KInductive)
    (types : List Export.InductiveType) : List Export.Recursor → Except Failure Unit
  | List.nil => pure ()
  | recDecl :: rest => do
    if recDecl.isUnsafe then throw (.decline .unsafe)
    checkLevelParamsUnique recDecl.levelParams
    let expectedNl := if kI.largeElim then kI.nlevels + 1 else kI.nlevels
    unless recDecl.levelParams.length == expectedNl do throw (.reject .arity)
    unless recDecl.all == types.map (·.name) do throw (.reject .shape)
    match st'.table.get? recDecl.name with
    | some (.recr pos' sNat metaOrders) =>
      unless pos' == pos do throw (.reject .shape)
      let (expectedNidx, expectedCtors) ← expectedRecSpec st' kI types sNat
      unless recDecl.numParams == kI.params.size &&
          recDecl.numIndices == expectedNidx &&
          recDecl.numMotives == kI.motiveCount &&
          recDecl.numMinors == kI.minorCount &&
          recDecl.k == kI.isK do
        throw (.reject .shape)
      let krty ← translateExportExpr stTypesCtors recDecl.levelParams List.nil false none 0 recDecl.type
      let krTerm ← translateExportExpr st' recDecl.levelParams List.nil false none 0
        (.const recDecl.name (recDecl.levelParams.map .param))
      unless checkKTermTypeStore st'.fuel st'.kE st'.ka expectedNl krTerm krty (Store.staged pos) do
        throw (.reject .shape)
      let (fl, fls) : FLevel × Array FLevel :=
        if kI.largeElim then
          (.param 0, Array.ofFn fun i : Fin kI.nlevels => FLevel.param (i.val + 1))
        else
          (.zero, FLevel.params kI.nlevels)
      let (outerTys, _) ← buildPermRecrOuterTys st'.kE st'.ctorOrders kI expectedNl pos sNat fls fl metaOrders
      checkIndRecRulesPost st' kI expectedNl outerTys sNat fls metaOrders krTerm
        recDecl.levelParams expectedCtors 0 Store.empty recDecl.rules
    | _ => throw (.reject .shape)
    checkIndRecsPost stTypesCtors st' pos kI types rest

def exportQuotKindToK : Export.QuotKind → KQuotKind
  | .type => .type
  | .ctor => .mk
  | .lift => .lift
  | .ind => .ind

/-- Prescribed Lean public name for each quotient primitive (`kernel/src/quotient.rs:18-27`). -/
def expectedQuotName : Export.QuotKind → Name
  | .type => `Quot
  | .ctor => `Quot.mk
  | .lift => `Quot.lift
  | .ind => `Quot.ind

/-- Canonical syntactic signature of each quotient primitive up to binder names and level
parameter names (`kernel/src/quotient.rs:128-183`). -/
def expectedQuotType (kind : Export.QuotKind) (lps : List Name) : Except Failure Export.Expr := do
  let eProp : Export.Expr := .sort .zero
  match kind, lps with
  | .type, u :: List.nil =>
    let su := Export.Expr.sort (.param u)
    pure (.forallE su (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) eProp)) su))
  | .ctor, u :: List.nil =>
    let su := Export.Expr.sort (.param u)
    let eQ := Export.Expr.const `Quot (.param u :: List.nil)
    pure (.forallE su (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) eProp))
      (.forallE (.bvar 1) (.app (.app eQ (.bvar 2)) (.bvar 1)))))
  | .lift, u :: v :: List.nil =>
    let su := Export.Expr.sort (.param u)
    let sv := Export.Expr.sort (.param v)
    let eQ := Export.Expr.const `Quot (.param u :: List.nil)
    let eEq := Export.Expr.const `Eq (.param v :: List.nil)
    pure (.forallE su
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) eProp))
        (.forallE sv
          (.forallE (.forallE (.bvar 2) (.bvar 1))
            (.forallE
              (.forallE (.bvar 3) (.forallE (.bvar 4)
                (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
                  (.app (.app (.app eEq (.bvar 4)) (.app (.bvar 3) (.bvar 2))) (.app (.bvar 3) (.bvar 1))))))
              (.forallE (.app (.app eQ (.bvar 4)) (.bvar 3)) (.bvar 3)))))))
  | .ind, u :: List.nil =>
    let su := Export.Expr.sort (.param u)
    let eQ := Export.Expr.const `Quot (.param u :: List.nil)
    let eQMk := Export.Expr.const `Quot.mk (.param u :: List.nil)
    pure (.forallE su
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) eProp))
        (.forallE (.forallE (.app (.app eQ (.bvar 1)) (.bvar 0)) eProp)
          (.forallE (.forallE (.bvar 2) (.app (.bvar 1) (.app (.app (.app eQMk (.bvar 3)) (.bvar 2)) (.bvar 0))))
            (.forallE (.app (.app eQ (.bvar 3)) (.bvar 2)) (.app (.bvar 2) (.bvar 0)))))))
  | _, _ => throw (.reject .arity)

def collectIndNames (types : List Export.InductiveType)
    (boundRecs : List (Name × Sum Nat Nat)) : List Name :=
  let fromTypes := types.foldl (fun acc ty => ty.ctors.foldl (fun a cn => cn :: a) (ty.name :: acc)) List.nil
  boundRecs.foldl (fun acc (rn, _) => rn :: acc) fromTypes

/-! ### Stepping a single raw `Export.Decl` -/

def stepRawDecl (st : RawState) (d : Export.Decl) : Except Failure RawState := do
  match d with
  | .«axiom» c isUnsafe =>
    if isUnsafe then throw (.decline .unsafe)
    checkNonQuotDeclName c.name
    if exprHasRootName "_nested" c.type then throw (.reject .shape)
    checkLevelParamsUnique c.levelParams
    checkFreshNames st.table ([c.name])
    let kty ← translateExportExpr st c.levelParams List.nil false none 0 c.type
    let some kE' := checkDecl st.fuel st.kE (KDecl.axiom c.levelParams.length kty) st.ka
      | throw (.reject .shape)
    let pos := st.kE.size
    pure { st with kE := kE', table := st.table.insert c.name (.const pos c.levelParams.length) }
  | .«def» c value safety hints =>
    if safety != .safe then throw (.decline .unsafe)
    checkNonQuotDeclName c.name
    if exprHasRootName "_nested" c.type || exprHasRootName "_nested" value then
      throw (.reject .shape)
    checkLevelParamsUnique c.levelParams
    checkFreshNames st.table ([c.name])
    let kty ← translateExportExpr st c.levelParams List.nil false none 0 c.type
    let kval ← translateExportExpr st c.levelParams List.nil false none 0 value
    let some kE' := checkDecl st.fuel st.kE
        (KDecl.def c.levelParams.length kty kval (some (hintsToHeight hints))) st.ka
      | throw (.reject .shape)
    let pos := st.kE.size
    let st' := {
      st with
      kE := kE'
      table := st.table.insert c.name (.const pos c.levelParams.length)
      defs := st.defs.insert c.name (c.levelParams, value)
    }
    pure (updateDefAccelMeta st' c.name pos)
  | .«theorem» c value =>
    checkNonQuotDeclName c.name
    if exprHasRootName "_nested" c.type || exprHasRootName "_nested" value then
      throw (.reject .shape)
    checkLevelParamsUnique c.levelParams
    checkFreshNames st.table ([c.name])
    let kty ← translateExportExpr st c.levelParams List.nil false none 0 c.type
    let kval ← translateExportExpr st c.levelParams List.nil false none 0 value
    let some kE' := checkDecl st.fuel st.kE (KDecl.theorem c.levelParams.length kty kval) st.ka
      | throw (.reject .shape)
    let pos := st.kE.size
    pure { st with kE := kE', table := st.table.insert c.name (.const pos c.levelParams.length) }
  | .«opaque» c value isUnsafe =>
    if isUnsafe then throw (.decline .unsafe)
    checkNonQuotDeclName c.name
    if exprHasRootName "_nested" c.type || exprHasRootName "_nested" value then
      throw (.reject .shape)
    checkLevelParamsUnique c.levelParams
    checkFreshNames st.table ([c.name])
    let kty ← translateExportExpr st c.levelParams List.nil false none 0 c.type
    let kval ← translateExportExpr st c.levelParams List.nil false none 0 value
    let some kE' := checkDecl st.fuel st.kE (KDecl.opaque c.levelParams.length kty kval) st.ka
      | throw (.reject .shape)
    let pos := st.kE.size
    pure { st with kE := kE', table := st.table.insert c.name (.const pos c.levelParams.length) }
  | .quot c kind =>
    unless c.name == expectedQuotName kind do throw (.reject .shape)
    if exprHasRootName "_nested" c.type then throw (.reject .shape)
    checkLevelParamsUnique c.levelParams
    let expectedNl := match kind with | .lift => 2 | _ => 1
    unless c.levelParams.length == expectedNl do throw (.reject .arity)
    checkFreshNames st.table ([c.name])
    -- Translate `c.type` in the predecessor state `st` BEFORE inserting `c.name`!
    let kty ← translateExportExpr st c.levelParams List.nil false none 0 c.type
    -- Require canonical syntactic quotient signature up to binder/level names (`quotient.rs:128-183`).
    let expTy ← expectedQuotType kind c.levelParams
    unless c.type == expTy do throw (.reject .shape)
    match kind with
    | .type =>
      let some (.ind eqPos 0) := st.table.get? `Eq | throw (.reject .eqShape)
      let some kE' := checkDecl st.fuel st.kE (KDecl.quot eqPos) st.ka
        | throw (.reject .eqShape)
      let pos := st.kE.size
      unless checkKClosedType st.fuel st.kE st.ka 1 kty do
        throw (.reject .shape)
      unless checkKTermType st.fuel kE' st.ka 1 (.head (.quot pos .type (FLevel.params 1))) kty do
        throw (.reject .shape)
      pure { st with kE := kE', table := st.table.insert c.name (.quot pos .type) }
    | .ctor =>
      let some (.quot pos .type) := st.table.get? `Quot | throw (.reject .shape)
      unless checkKTermType st.fuel st.kE st.ka 1 (.head (.quot pos .mk (FLevel.params 1))) kty do
        throw (.reject .shape)
      pure { st with table := st.table.insert c.name (.quot pos .mk) }
    | .lift =>
      let some (.quot pos .type) := st.table.get? `Quot | throw (.reject .shape)
      let some (.quot posMk .mk) := st.table.get? `Quot.mk | throw (.reject .shape)
      unless posMk == pos do throw (.reject .shape)
      unless checkKTermType st.fuel st.kE st.ka 2 (.head (.quot pos .lift (FLevel.params 2))) kty do
        throw (.reject .shape)
      pure { st with table := st.table.insert c.name (.quot pos .lift) }
    | .ind =>
      let some (.quot pos .type) := st.table.get? `Quot | throw (.reject .shape)
      let some (.quot posMk .mk) := st.table.get? `Quot.mk | throw (.reject .shape)
      unless posMk == pos do throw (.reject .shape)
      unless checkKTermType st.fuel st.kE st.ka 1 (.head (.quot pos .ind (FLevel.params 1))) kty do
        throw (.reject .shape)
      pure { st with table := st.table.insert c.name (.quot pos .ind) }
  | .«inductive» types ctors recs =>
    let first ← checkStep1IndPre types ctors recs
    let sortNames := types.map (·.name)
    let kParams ← extractFirstParams st first
    checkStep2CtorParams st first.levelParams first.numParams kParams ctors
    checkStep3Uniformity sortNames first.levelParams first.numParams ctors
    checkStep4CtorShapes sortNames first.levelParams first.numParams types ctors
    let (kI, metaOrders, boundRecs) ← analyzeRawInductive st first kParams types ctors recs
    checkStep1IndPost st.table types recs kI.auxSorts.size
    let pos := st.kE.size
    let some kE' := checkDecl st.fuel st.kE (KDecl.inductive kI) st.ka
      | throw (.reject .shape)
    -- Neither `stTypes` nor `stTypesCtors` inserts `(pos, _)` into `ctorOrders`, so projections
    -- targeting the block being declared are rejected during constructor and recursor signature translation.
    let stTypes : RawState := {
      st with
      kE := kE'
      table := insertIndTypeBindings st.table pos types
    }
    let stTypesCtors0 : RawState := {
      st with
      kE := kE'
      table := insertIndTypeCtorTable st.table pos types metaOrders
    }
    let (table, ctorOrders, ctorNames) :=
      insertIndBindings st.table st.ctorOrders st.ctorNames pos types metaOrders boundRecs
    let stMid := { st with kE := kE', table, ctorOrders, ctorNames }
    checkIndShapePost stMid pos kI first kParams types ctors recs boundRecs
    checkIndTypesPost st stMid pos kI 0 types
    checkIndCtorsPost stTypes stMid pos kI.nlevels ctors
    let st' := updateIndAccelMetaList stMid pos 0 types
    let stTypesCtors : RawState := { stTypesCtors0 with ka := st'.ka }
    checkIndRecsPost stTypesCtors st' pos kI types recs
    pure st'

/-- Pure list-based raw declaration stream checker (specified and wrapped for streaming in `RawSound.lean`). -/
def checkRawDeclsFrom (st : RawState) : List Export.Decl → Except Failure RawState
  | List.nil => pure st
  | d :: ds => do
    let st' ← stepRawDecl st d
    checkRawDeclsFrom st' ds

def checkRawDecls (fuel : Nat) (ds : List Export.Decl) : Except Failure RawState :=
  checkRawDeclsFrom (RawState.initial fuel) ds

end Metalean.Checker.Value
