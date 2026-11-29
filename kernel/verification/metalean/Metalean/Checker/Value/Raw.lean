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
  /-- Reserved generated recursor name omitted on export (`ideas/inductive-admission.md` §1):
  blocks future redeclaration of the name while resolving to no term binding. -/
  | reserved
  deriving Inhabited

/-- Whether an inductive block's recursor eliminates into arbitrary universes (has a motive
universe parameter), matching Lean's `eliminates_only_into_prop` (`kernel/src/inductive.rs`). -/
def KInductive.largeElim (kI : KInductive) : Bool :=
  kLevelLe kI.nlevels (.succ .zero) kI.level || (kI.nsorts == 1 && kI.isSubsingleton)

/-- Retained installed public source syntax of an admitted inductive block
(`ideas/inductive-admission.md` §6), used to specialize nested container copies from public
source constructors rather than internal positional representations. -/
structure StoredIndSource where
  levelParams : List Name
  numParams : Nat
  numNested : Nat
  all : List Name
  formerTypes : Array Export.Expr
  ctors : Array (Array (Name × Export.Expr))
  deriving Inhabited

/-- Mutable-style state of the executable value-kernel raw stream checker. -/
structure RawState where
  kE : KEnv
  ka : KAccel
  table : Std.HashMap Name KBinding
  /-- Map from `(indPos, sort)` to each constructor's `metaOrder` (for `.proj` and `.recr`). -/
  ctorOrders : Std.HashMap (Nat × Nat) (Array (Array Nat))
  /-- Map from `(indPos, sort)` to each constructor's public Lean name (for auxiliary recursor rules). -/
  ctorNames : Std.HashMap (Nat × Nat) (Array Name) := ∅
  /-- Retained installed public source syntax per admitted inductive block position (`§6`). -/
  indSources : Std.HashMap Nat StoredIndSource := ∅
  fuel : Nat
  deriving Inhabited

def RawState.initial (fuel : Nat := 10000) : RawState where
  kE := #[.inductive kPUnitBlock]
  ka := { punitPos? := some 0 }
  table := ∅
  ctorOrders := ∅
  ctorNames := ∅
  indSources := ∅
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
    | none | some .reserved => throw (.reject (.unknownName name))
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
      | none =>
        match st.table.get? `Nat with
        | some (.ind _ _) => throw (.decline .literal)
        | _ => throw (.reject .shape)
    | .stringLit s =>
      match st.ka.strPos? with
      | some sa => pure (.strLit sa.pos s)
      | none =>
        match st.table.get? `String with
        | some (.ind _ _) => throw (.decline .literal)
        | _ => throw (.reject .shape)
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
      | none =>
        match st.table.get? `Nat with
        | some (.ind _ _) => throw (.decline .literal)
        | _ => throw (.reject .shape)
    | .stringLit s =>
      match st.ka.strPos? with
      | some sa => pure (.strLit sa.pos s)
      | none =>
        match st.table.get? `String with
        | some (.ind _ _) => throw (.decline .literal)
        | _ => throw (.reject .shape)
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

/-! ### Level substitution (§11), source specialization (§6), and raw auxiliary keys (§7) -/

/-- Structural component-prefix test on Lean `Name`s (`stock src/util/name.cpp:363-375`),
used to verify owner-prefix constructors on copied nested siblings (`ideas/inductive-admission.md` §6). -/
def nameHasPrefix (pref : Name) : Name → Bool
  | .anonymous => pref == .anonymous
  | nm@(.str p _) => pref == nm || nameHasPrefix pref p
  | nm@(.num p _) => pref == nm || nameHasPrefix pref p

/-- Syntactic `is_not_zero` on raw `Export.Level` (`ideas/inductive-admission.md` §§8, 11). -/
def isNotZeroExportLevel : Export.Level → Bool
  | .zero | .param _ => false
  | .succ _ => true
  | .max a b => isNotZeroExportLevel a || isNotZeroExportLevel b
  | .imax _ b => isNotZeroExportLevel b

def stripSuccExport : Export.Level → Export.Level × Nat
  | .succ l =>
    let (b, n) := stripSuccExport l
    (b, n + 1)
  | l => (l, 0)

/-- Smart `max` constructor for level substitution (`ideas/inductive-admission.md` §11). -/
def mkMaxExport (a b : Export.Level) : Export.Level :=
  if a == b then a
  else if a == .zero then b
  else if b == .zero then a
  else match b with
    | .max x y => if x == a || y == a then b else
      match a with
      | .max u v => if u == b || v == b then a else
        let (ba, oa) := stripSuccExport a
        let (bb, ob) := stripSuccExport b
        if ba == bb then (if oa ≥ ob then a else b) else .max a b
      | _ =>
        let (ba, oa) := stripSuccExport a
        let (bb, ob) := stripSuccExport b
        if ba == bb then (if oa ≥ ob then a else b) else .max a b
    | _ =>
      match a with
      | .max u v => if u == b || v == b then a else
        let (ba, oa) := stripSuccExport a
        let (bb, ob) := stripSuccExport b
        if ba == bb then (if oa ≥ ob then a else b) else .max a b
      | _ =>
        let (ba, oa) := stripSuccExport a
        let (bb, ob) := stripSuccExport b
        if ba == bb then (if oa ≥ ob then a else b) else .max a b

/-- Smart `imax` constructor for level substitution (`ideas/inductive-admission.md` §11). -/
def mkIMaxExport (a b : Export.Level) : Export.Level :=
  if isNotZeroExportLevel b then mkMaxExport a b
  else if b == .zero then .zero
  else if a == .zero || a == .succ .zero then b
  else if a == b then a
  else .imax a b

/-- Positional structural equality comparing a source level in `srcLps` against a substituted level
in `dstLps`, so universe binder renaming does not affect unchanged-child checks (§11). -/
def levelEqPositional (srcLps dstLps : List Name) : Export.Level → Export.Level → Bool
  | .zero, .zero => true
  | .param p1, .param p2 =>
    match srcLps.idxOf? p1, dstLps.idxOf? p2 with
    | some i1, some i2 => i1 == i2
    | _, _ => p1 == p2
  | .succ a1, .succ a2 => levelEqPositional srcLps dstLps a1 a2
  | .max a1 b1, .max a2 b2 =>
    levelEqPositional srcLps dstLps a1 a2 && levelEqPositional srcLps dstLps b1 b2
  | .imax a1 b1, .imax a2 b2 =>
    levelEqPositional srcLps dstLps a1 a2 && levelEqPositional srcLps dstLps b1 b2
  | _, _ => false

/-- Simultaneous level substitution preserving positionally unchanged `succ`/`max`/`imax` nodes
(`ideas/inductive-admission.md` §11). -/
def instExportLevel (srcLps dstLps : List Name) (σ : Name → Export.Level) : Export.Level → Export.Level
  | .zero => .zero
  | .param p => σ p
  | .succ a =>
    let a' := instExportLevel srcLps dstLps σ a
    .succ a'
  | .max a b =>
    let a' := instExportLevel srcLps dstLps σ a
    let b' := instExportLevel srcLps dstLps σ b
    if levelEqPositional srcLps dstLps a a' && levelEqPositional srcLps dstLps b b' then
      .max a' b'
    else mkMaxExport a' b'
  | .imax a b =>
    let a' := instExportLevel srcLps dstLps σ a
    let b' := instExportLevel srcLps dstLps σ b
    if levelEqPositional srcLps dstLps a a' && levelEqPositional srcLps dstLps b b' then
      .imax a' b'
    else mkIMaxExport a' b'

def instExportExprLevels (srcLps dstLps : List Name) (ls : List Export.Level) : Export.Expr → Export.Expr :=
  let σ : Name → Export.Level := fun p => ((srcLps.zip ls).lookup p).getD (.param p)
  let rec go : Export.Expr → Export.Expr
    | .bvar i => .bvar i
    | .sort l => .sort (instExportLevel srcLps dstLps σ l)
    | .const nm us => .const nm (us.map (instExportLevel srcLps dstLps σ))
    | .app f a => .app (go f) (go a)
    | .lam t b => .lam (go t) (go b)
    | .forallE t b => .forallE (go t) (go b)
    | .letE t v b => .letE (go t) (go v) (go b)
    | .proj nm idx s => .proj nm idx (go s)
    | .natLit n => .natLit n
    | .stringLit s => .stringLit s
  go

def liftExportExpr (shift : Nat) : Nat → Export.Expr → Export.Expr
  | d, .bvar i => if i < d then .bvar i else .bvar (i + shift)
  | _, .sort l => .sort l
  | _, .const nm us => .const nm us
  | d, .app f a => .app (liftExportExpr shift d f) (liftExportExpr shift d a)
  | d, .lam t b => .lam (liftExportExpr shift d t) (liftExportExpr shift (d + 1) b)
  | d, .forallE t b => .forallE (liftExportExpr shift d t) (liftExportExpr shift (d + 1) b)
  | d, .letE t v b =>
    .letE (liftExportExpr shift d t) (liftExportExpr shift d v) (liftExportExpr shift (d + 1) b)
  | d, .proj nm idx s => .proj nm idx (liftExportExpr shift d s)
  | _, .natLit n => .natLit n
  | _, .stringLit s => .stringLit s

/-- Lower free de Bruijn variables `≥ d + shift` down by `shift` (used to abstract nested
container parameters over outer `P` after verifying `!hasLocalBelow shift 0`). -/
def lowerExportExpr (shift : Nat) : Nat → Export.Expr → Export.Expr
  | d, .bvar i => if i < d then .bvar i else .bvar (i - shift)
  | _, .sort l => .sort l
  | _, .const nm us => .const nm us
  | d, .app f a => .app (lowerExportExpr shift d f) (lowerExportExpr shift d a)
  | d, .lam t b => .lam (lowerExportExpr shift d t) (lowerExportExpr shift (d + 1) b)
  | d, .forallE t b => .forallE (lowerExportExpr shift d t) (lowerExportExpr shift (d + 1) b)
  | d, .letE t v b =>
    .letE (lowerExportExpr shift d t) (lowerExportExpr shift d v) (lowerExportExpr shift (d + 1) b)
  | d, .proj nm idx s => .proj nm idx (lowerExportExpr shift d s)
  | _, .natLit n => .natLit n
  | _, .stringLit s => .stringLit s

/-- Simultaneous capture-avoiding substitution of `ds` (`[d_0, ..., d_{q-1}]`, each scoped over
outer `P`) for the `q` outermost bound variables (`q - 1` down to `0`) of a container body. -/
def substContainerParams (ds : Array Export.Expr) : Nat → Export.Expr → Export.Expr
  | h, .bvar i =>
    if i < h then .bvar i
    else
      let rel := i - h
      if rel < ds.size then
        match ds[ds.size - 1 - rel]? with
        | some d => liftExportExpr h 0 d
        | none => .bvar i
      else .bvar (i - ds.size)
  | _, .sort l => .sort l
  | _, .const nm us => .const nm us
  | h, .app f a => .app (substContainerParams ds h f) (substContainerParams ds h a)
  | h, .lam t b => .lam (substContainerParams ds h t) (substContainerParams ds (h + 1) b)
  | h, .forallE t b => .forallE (substContainerParams ds h t) (substContainerParams ds (h + 1) b)
  | h, .letE t v b =>
    .letE (substContainerParams ds h t) (substContainerParams ds h v) (substContainerParams ds (h + 1) b)
  | h, .proj nm idx s => .proj nm idx (substContainerParams ds h s)
  | _, .natLit n => .natLit n
  | _, .stringLit s => .stringLit s

/-- Specialize an installed public container constructor type `origCtorTy` at raw levels `ls`
(targeting `dstLps`) and raw parameter trees `ds` over outer `P` (`ideas/inductive-admission.md` §6). -/
def specializeContainerCtor (dstLps : List Name) (src : StoredIndSource) (ls : List Export.Level)
    (ds : List Export.Expr) (origCtorTy : Export.Expr) : Except Failure Export.Expr := do
  let ty1 := instExportExprLevels src.levelParams dstLps ls origCtorTy
  let (_, body) ← takeForallsDirect src.numParams ty1
  pure (substContainerParams ds.toArray 0 body)

/-- Raw source auxiliary member key (`ideas/inductive-admission.md` §7):
`(block_id(C), member_ord(C), raw_ls, raw_ds_over_P)`, compared strictly by structural equality
on raw `Export.Level` and `Export.Expr` trees (never semantic level eq, never defeq). -/
structure RawAuxKey where
  containerPos : Nat
  sort : Nat
  levels : List Export.Level
  params : List Export.Expr
  deriving DecidableEq

/-- One contiguously allocated sibling group in nested discovery (`ideas/inductive-admission.md` §7). -/
structure AuxGroup where
  base : Nat
  size : Nat
  containerPos : Nat
  isOrdinary : Bool
  members : List Name
  levels : List Export.Level
  params : List Export.Expr
  deriving DecidableEq

/-- Whether `e` mentions any primary family name in `sortNames` or any `_nested.<k>` placeholder. -/
def mentionsActive (sortNames : List Name) : Export.Expr → Bool
  | .bvar _ | .sort _ | .natLit _ | .stringLit _ => false
  | .const n _ => sortNames.contains n || (parseAuxPlaceholder? n).isSome
  | .app f a | .lam f a | .forallE f a => mentionsActive sortNames f || mentionsActive sortNames a
  | .letE t v b => mentionsActive sortNames t || mentionsActive sortNames v || mentionsActive sortNames b
  | .proj _ _ s => mentionsActive sortNames s

/-- `hasOcc` over active families (primary `sortNames` + `_nested.<k>` placeholders + projection
owners + §3 literal support names, `ideas/inductive-admission.md` §5). -/
def hasOccActive (sortNames : List Name) : Export.Expr → Bool
  | .bvar _ | .sort _ => false
  | .const n _ => sortNames.contains n || (parseAuxPlaceholder? n).isSome
  | .proj n _ s => sortNames.contains n || (parseAuxPlaceholder? n).isSome || hasOccActive sortNames s
  | .app f a | .lam f a | .forallE f a => hasOccActive sortNames f || hasOccActive sortNames a
  | .letE t v b => hasOccActive sortNames t || hasOccActive sortNames v || hasOccActive sortNames b
  | .natLit _ => sortNames.any natLitNames.contains
  | .stringLit _ => sortNames.any strLitNames.contains

/-- Whether `e` (under `d` internal binders at constructor field `leanPos`) is syntactically
independent of all earlier recursive field positions in `earlierRec` (`ideas/inductive-admission.md` §5). -/
def independentRec (leanPos : Nat) (earlierRec : List Nat) : Nat → Export.Expr → Bool
  | d, .bvar i =>
    if i < d then true
    else
      let k := i - d
      if k < leanPos then !earlierRec.contains (leanPos - 1 - k)
      else true
  | _, .sort _ | _, .const _ _ | _, .natLit _ | _, .stringLit _ => true
  | d, .app f a => independentRec leanPos earlierRec d f && independentRec leanPos earlierRec d a
  | d, .lam t b | d, .forallE t b =>
    independentRec leanPos earlierRec d t && independentRec leanPos earlierRec (d + 1) b
  | d, .letE t v b =>
    independentRec leanPos earlierRec d t && independentRec leanPos earlierRec d v &&
    independentRec leanPos earlierRec (d + 1) b
  | d, .proj _ _ s => independentRec leanPos earlierRec d s

/-- Look up raw source key `key` in `queue`, or verify owner-prefix and literal parameter prefix
on every copied sibling of container `src` (§6) and allocate all `src.all` siblings contiguously (§7). -/
def findOrEnqueueRawAuxGroup (src : StoredIndSource) (queue : Array RawAuxKey)
    (groups : Array AuxGroup) (key : RawAuxKey) :
    Except Failure (Nat × Array RawAuxKey × Array AuxGroup) := do
  match queue.findIdx? (· == key) with
  | some idx => pure (idx, queue, groups)
  | none =>
    unless key.sort < src.all.length && src.ctors.size == src.all.length &&
        src.formerTypes.size == src.all.length do
      throw .internal
    -- §6: require structural owner prefix `J` on every installed public constructor name of every
    -- sibling `J`, and a literal `src.numParams` outer `Π` prefix on every sibling's installed former.
    unless (List.range src.all.length).all (fun s' =>
        match src.all[s']?, src.ctors[s']?, src.formerTypes[s']? with
        | some jName, some sCtors, some fTy =>
          sCtors.all (fun (cn, _) => nameHasPrefix jName cn) &&
          (takeForallsDirect? src.numParams fTy).isSome
        | _, _, _ => false) do
      throw (.reject .shape)
    let base := queue.size
    let newKeys : Array RawAuxKey :=
      Array.ofFn fun s' : Fin src.all.length => { key with sort := s'.val }
    let q := queue ++ newKeys
    let grp : AuxGroup := {
      base := base
      size := src.all.length
      containerPos := key.containerPos
      isOrdinary := src.numNested == 0
      members := src.all
      levels := key.levels
      params := key.params
    }
    pure (base + key.sort, q, groups.push grp)

/-- Try outermost prior-inductive nested container replacement on `e` (§6). Returns `some res`
when `e` is a container head hit whose parameters mention an active family, or `none` to descend. -/
def tryReplaceNestedHead (st : RawState) (lps sortNames : List Name) (nparams shift : Nat)
    (e : Export.Expr) (queue : Array RawAuxKey) (groups : Array AuxGroup) :
    Except Failure (Option (Export.Expr × Array RawAuxKey × Array AuxGroup)) := do
  let (hd, args) := spineOfExport e
  match hd with
  | .const nm us =>
    match st.table.get? nm with
    | some (.ind cPos cSort) =>
      match st.indSources.get? cPos with
      | some src =>
        let q := src.numParams
        let rawDs := args.take q
        if args.length ≥ q && us.length == src.levelParams.length &&
            rawDs.any (mentionsActive sortNames) then
          if rawDs.any (hasLocalBelow shift 0) then
            throw (.reject .positivity)
          let normDs := rawDs.map (lowerExportExpr shift 0)
          let (auxIdx, queue', groups') ← findOrEnqueueRawAuxGroup src queue groups
            { containerPos := cPos, sort := cSort, levels := us, params := normDs }
          let ph := Export.Expr.const (auxPlaceholderName auxIdx) (lps.map Export.Level.param)
          let paramVars := (List.range nparams).map fun p =>
            Export.Expr.bvar (nparams + shift - 1 - p)
          pure (some ((paramVars ++ args.drop q).foldl Export.Expr.app ph, queue', groups'))
        else pure none
      | none => pure none
    | _ => pure none
  | _ => pure none

/-- Pure syntactic nested-occurrence discovery and replacement walk (`ideas/inductive-admission.md` §6):
runs on post-parameter source bodies (at `shift` binders past `nparams`), stops at the outermost
prior-inductive container hit whose parameter arguments mention an active family, requires those
parameters to be closed over outer `P`, allocates all siblings contiguously via `RawAuxKey`, and
preserves trailing index arguments untouched. -/
def replaceNestedBody (st : RawState) (lps sortNames : List Name) (nparams : Nat) :
    Nat → Export.Expr → Array RawAuxKey → Array AuxGroup →
    Except Failure (Export.Expr × Array RawAuxKey × Array AuxGroup)
  | shift, e, queue, groups => do
    match (← tryReplaceNestedHead st lps sortNames nparams shift e queue groups) with
    | some res => pure res
    | none =>
      match e with
      | .app a b =>
        let (a', q1, g1) ← replaceNestedBody st lps sortNames nparams shift a queue groups
        let (b', q2, g2) ← replaceNestedBody st lps sortNames nparams shift b q1 g1
        pure (.app a' b', q2, g2)
      | .forallE t b =>
        let (t', q1, g1) ← replaceNestedBody st lps sortNames nparams shift t queue groups
        let (b', q2, g2) ← replaceNestedBody st lps sortNames nparams (shift + 1) b q1 g1
        pure (.forallE t' b', q2, g2)
      | .lam t b =>
        let (t', q1, g1) ← replaceNestedBody st lps sortNames nparams shift t queue groups
        let (b', q2, g2) ← replaceNestedBody st lps sortNames nparams (shift + 1) b q1 g1
        pure (.lam t' b', q2, g2)
      | .letE t v b =>
        let (t', q1, g1) ← replaceNestedBody st lps sortNames nparams shift t queue groups
        let (v', q2, g2) ← replaceNestedBody st lps sortNames nparams shift v q1 g1
        let (b', q3, g3) ← replaceNestedBody st lps sortNames nparams (shift + 1) b q2 g2
        pure (.letE t' v' b', q3, g3)
      | .proj nm idx s =>
        let (s', q1, g1) ← replaceNestedBody st lps sortNames nparams shift s queue groups
        pure (.proj nm idx s', q1, g1)
      | _ => pure (e, queue, groups)

/-- Maximum auxiliary views processed before resource decline (`ideas/inductive-admission.md` §7). -/
abbrev maxNestedViews : Nat := 256

/-- Result of §§6–7 syntactic source nested discovery: ordered raw auxiliary keys, allocated
contiguous groups, and post-parameter replaced source bodies for all primary and auxiliary ctors. -/
structure DiscoveryResult where
  auxQueue : Array RawAuxKey
  groups : Array AuxGroup
  primReplaced : Array (Array Export.Expr)
  auxReplaced : Array (Array Export.Expr)

/-- Discover nested occurrences across all constructors of one primary sort. -/
def discoverPrimaryCtors (st : RawState) (lps sortNames : List Name) (nparams : Nat)
    (ctors : List Export.Constructor) :
    List Name → Array RawAuxKey → Array AuxGroup → Array Export.Expr →
    Except Failure (Array Export.Expr × Array RawAuxKey × Array AuxGroup)
  | List.nil, queue, groups, acc => pure (acc, queue, groups)
  | cname :: rest, queue, groups, acc => do
    let some ctor := ctors.find? (·.name == cname) | throw (.reject .shape)
    let (_, ctorRest) ← takeForallsDirect nparams ctor.type
    let (restRepl, q', g') ← replaceNestedBody st lps sortNames nparams 0 ctorRest queue groups
    discoverPrimaryCtors st lps sortNames nparams ctors rest q' g' (acc.push restRepl)

/-- Discover nested occurrences across all primary sorts in declaration order. -/
def discoverPrimarySorts (st : RawState) (lps sortNames : List Name) (nparams : Nat)
    (ctors : List Export.Constructor) :
    List Export.InductiveType → Array RawAuxKey → Array AuxGroup → Array (Array Export.Expr) →
    Except Failure (Array (Array Export.Expr) × Array RawAuxKey × Array AuxGroup)
  | List.nil, queue, groups, acc => pure (acc, queue, groups)
  | ty :: rest, queue, groups, acc => do
    let (sRepl, q', g') ← discoverPrimaryCtors st lps sortNames nparams ctors ty.ctors queue groups #[]
    discoverPrimarySorts st lps sortNames nparams ctors rest q' g' (acc.push sRepl)

/-- Specialize and run syntactic nested replacement on all installed public constructors of one
copied auxiliary view. -/
def discoverAuxCtors (st : RawState) (lps sortNames : List Name) (nparams : Nat)
    (src : StoredIndSource) (key : RawAuxKey) :
    List (Name × Export.Expr) → Array RawAuxKey → Array AuxGroup → Array Export.Expr →
    Except Failure (Array Export.Expr × Array RawAuxKey × Array AuxGroup)
  | List.nil, queue, groups, acc => pure (acc, queue, groups)
  | (_, origCtorTy) :: rest, queue, groups, acc => do
    let bodySpec ← specializeContainerCtor lps src key.levels key.params origCtorTy
    let (bodyRepl, q', g') ← replaceNestedBody st lps sortNames nparams 0 bodySpec queue groups
    discoverAuxCtors st lps sortNames nparams src key rest q' g' (acc.push bodyRepl)

/-- Drain the FIFO auxiliary discovery queue up to `fuel` views (`maxNestedViews = 256`). -/
def drainAuxQueue (st : RawState) (lps sortNames : List Name) (nparams : Nat) :
    Nat → Nat → Array RawAuxKey → Array AuxGroup → Array (Array Export.Expr) →
    Except Failure (Array RawAuxKey × Array AuxGroup × Array (Array Export.Expr))
  | fuel, cursor, queue, groups, auxRepl =>
    if h : cursor < queue.size then
      match fuel with
      | 0 => throw (.decline .nestedLimit)
      | fuel' + 1 => do
        let key := queue[cursor]
        let some src := st.indSources.get? key.containerPos | throw .internal
        let some sCtors := src.ctors[key.sort]? | throw .internal
        let (aRepl, q', g') ←
          discoverAuxCtors st lps sortNames nparams src key sCtors.toList queue groups #[]
        drainAuxQueue st lps sortNames nparams fuel' (cursor + 1) q' g' (auxRepl.push aRepl)
    else
      pure (queue, groups, auxRepl)

/-- Run FIFO syntactic source nested discovery over primary families and allocated container
siblings (`ideas/inductive-admission.md` §§6–7). Opens each primary constructor's `np` literal
parameters before scanning its body (never scanning parameter domains), specializes each queued
container sibling from its retained installed public source constructors using §11 `instExportLevel`,
and enforces the 256-view resource cap (`.decline .nestedLimit`). -/
def runNestedDiscovery (st : RawState) (lps sortNames : List Name) (nparams : Nat)
    (types : List Export.InductiveType) (ctors : List Export.Constructor) :
    Except Failure DiscoveryResult := do
  let (primReplaced, q0, g0) ←
    discoverPrimarySorts st lps sortNames nparams ctors types #[] #[] #[]
  let (auxQueue, groups, auxReplaced) ←
    drainAuxQueue st lps sortNames nparams maxNestedViews 0 q0 g0 #[]
  pure { auxQueue, groups, primReplaced, auxReplaced }

/-- §7 conservative unsupported-fragment guard 1 (`has_own_prefix`, `inductive.rs:2115-2131`):
for an ordinary group (`numNested = 0`), true iff some parameter `d` has spine headed by a
member of `g.members` whose arguments structurally equal a strict prefix of `g.params`. -/
def groupHasOwnPrefix (g : AuxGroup) : Bool :=
  g.isOrdinary &&
  g.params.any fun d =>
    let (hd, pref) := spineOfExport d
    match hd with
    | .const nm _ =>
      g.members.contains nm &&
      decide (pref.length < g.params.length) &&
      pref == g.params.take pref.length
    | _ => false

/-- Collect all auxiliary view indices referenced via `_nested.<a_idx>` inside `e`. -/
def collectAuxRefs : Export.Expr → List Nat
  | .const nm _ =>
    match parseAuxPlaceholder? nm with
    | some a => a :: List.nil
    | none => List.nil
  | .app f a | .lam f a | .forallE f a => collectAuxRefs f ++ collectAuxRefs a
  | .letE t v b => collectAuxRefs t ++ collectAuxRefs v ++ collectAuxRefs b
  | .proj _ _ s => collectAuxRefs s
  | _ => List.nil

/-- Map auxiliary view index `a` to its owning group index in `groups`. -/
def groupOfAux (groups : Array AuxGroup) (a : Nat) : Option Nat :=
  groups.findIdx? fun g => g.base ≤ a && a < g.base + g.size

/-- §7 conservative unsupported-fragment guard 2 (`group_order`, `inductive.rs:2137-2232`):
true iff the directed dependency graph between distinct ordinary groups (edge `g → h` when
a specialized replaced constructor body of group `g` mentions a private family of group `h`)
is acyclic. -/
def ordinaryGroupsAcyclic (groups : Array AuxGroup) (auxReplaced : Array (Array Export.Expr)) : Bool :=
  let ng := groups.size
  let ordCount := (List.range ng).foldl (fun acc g =>
    match groups[g]? with
    | some grp => if grp.isOrdinary then acc + 1 else acc
    | none => acc) 0
  -- Build deduplicated outgoing edges `from -> to` between distinct ordinary groups.
  let edges : Array (List Nat) := Array.ofFn fun g : Fin ng =>
    let grp := groups[g]
    if !grp.isOrdinary then List.nil
    else
      let rawTargets := (List.range grp.size).foldl (fun acc off =>
        let a := grp.base + off
        match auxReplaced[a]? with
        | some bodies =>
          bodies.foldl (fun acc2 e =>
            (collectAuxRefs e).foldl (fun acc3 ref =>
              match groupOfAux groups ref with
              | some h =>
                if h != g.val then
                  match groups[h]? with
                  | some hGrp => if hGrp.isOrdinary then h :: acc3 else acc3
                  | none => acc3
                else acc3
              | none => acc3) acc2) acc
        | none => acc) List.nil
      rawTargets.eraseDups
  -- Kahn's topological sort over ordinary groups (bounded by `ng` rounds).
  let rec kahn : Nat → List Nat → List Nat
    | 0, resolved => resolved
    | fuel + 1, resolved =>
      let newlyReady := (List.range ng).filter fun g =>
        !resolved.contains g &&
        match groups[g]? with
        | some grp => grp.isOrdinary && (edges[g]?.getD List.nil).all resolved.contains
        | none => false
      if newlyReady.isEmpty then resolved
      else kahn fuel (resolved ++ newlyReady)
  (kahn ng List.nil).length == ordCount

/-- Step 7 conservative unsupported-fragment declines (`ideas/inductive-admission.md` §7):
declines with `.decline .nested` (never reject, never accept) if any ordinary group triggers
`has_own_prefix` or if distinct ordinary groups form a directed dependency cycle. -/
def checkStep7NestedGuards (groups : Array AuxGroup) (auxReplaced : Array (Array Export.Expr)) :
    Except Failure Unit := do
  if groups.any groupHasOwnPrefix then throw (.decline .nested)
  if !ordinaryGroupsAcyclic groups auxReplaced then throw (.decline .nested)

/-! ### Step 5: Positivity and field exchange via certified full kernel WHNF in `F_temp` -/

/-- Whether `e` mentions any constant, inductive, constructor, recursor, quotient, or projection
at position `≥ p0` (the active family axioms in `F_temp`). -/
def kExprHasActiveFrom (p0 : Nat) (e : KExpr) : Bool :=
  !kExprAll (fun _ node =>
    match node with
    | .const pos _ | .ind pos _ _ _ _ | .ctor pos _ _ _ _ _ _ | .recr pos _ _ _ _ _ _ _ _
    | .proj _ pos _ _ _ | .quot pos _ _ _ | .quotMk pos _ _ _ _
    | .quotLift pos _ _ _ _ _ _ _ _ | .quotInd pos _ _ _ _ _ _ => decide (pos < p0)
    | .head kh =>
      match kh with
      | .ind pos _ _ | .ctor pos _ _ _ | .recr pos _ _ _ | .quot pos _ _ => decide (pos < p0)
    | _ => true) 0 e

/-- Whether `KExpr` `e` (under `extra` internal binders at field position `leanPos`) avoids
referencing any earlier recursive field position in `earlierRec`. -/
def kExprIndepOfRec (leanPos : Nat) (earlierRec : List Nat) (extra : Nat) (e : KExpr) : Bool :=
  kExprAll (fun d node =>
    match node with
    | .bvar i =>
      if i < d then true
      else
        let k := i - d
        if k < leanPos then !earlierRec.contains (leanPos - 1 - k)
        else true
    | _ => true) extra e

mutual
/-- Remap free de Bruijn variables `≥ depth` in a `KExpr` using `bmap` (thinning from source
field context into `ordCtx` or canonical `ctxF`). -/
def kExprRemapBVars (bmap : Nat → Option Nat) (depth : Nat) : KExpr → Option KExpr
  | .bvar i =>
    if i < depth then some (.bvar i)
    else (bmap (i - depth)).map (fun j => .bvar (j + depth))
  | .sort fl => some (.sort fl)
  | .const p ls => some (.const p ls)
  | .head kh => some (.head kh)
  | .ind p s ls ps is => do
    let ps' ← kExprArrRemapBVars bmap depth ps
    let is' ← kExprArrRemapBVars bmap depth is
    some (.ind p s ls ps' is')
  | .ctor p s c ls ps fds recFds => do
    let ps' ← kExprArrRemapBVars bmap depth ps
    let fds' ← kExprArrRemapBVars bmap depth fds
    let recFds' ← kExprArrRemapBVars bmap depth recFds
    some (.ctor p s c ls ps' fds' recFds')
  | .recr p s ls l ps ms mins is maj => do
    let ps' ← kExprArrRemapBVars bmap depth ps
    let ms' ← kExprArrRemapBVars bmap depth ms
    let mins' ← kExprArrRemapBVars bmap depth mins
    let is' ← kExprArrRemapBVars bmap depth is
    let maj' ← kExprRemapBVars bmap depth maj
    some (.recr p s ls l ps' ms' mins' is' maj')
  | .quot p l α r => do
    let α' ← kExprRemapBVars bmap depth α
    let r' ← kExprRemapBVars bmap depth r
    some (.quot p l α' r')
  | .quotMk p l α r a => do
    let α' ← kExprRemapBVars bmap depth α
    let r' ← kExprRemapBVars bmap depth r
    let a' ← kExprRemapBVars bmap depth a
    some (.quotMk p l α' r' a')
  | .quotLift p l1 l2 α r β f h a => do
    let α' ← kExprRemapBVars bmap depth α
    let r' ← kExprRemapBVars bmap depth r
    let β' ← kExprRemapBVars bmap depth β
    let f' ← kExprRemapBVars bmap depth f
    let h' ← kExprRemapBVars bmap depth h
    let a' ← kExprRemapBVars bmap depth a
    some (.quotLift p l1 l2 α' r' β' f' h' a')
  | .quotInd p l α r β f a => do
    let α' ← kExprRemapBVars bmap depth α
    let r' ← kExprRemapBVars bmap depth r
    let β' ← kExprRemapBVars bmap depth β
    let f' ← kExprRemapBVars bmap depth f
    let a' ← kExprRemapBVars bmap depth a
    some (.quotInd p l α' r' β' f' a')
  | .natLit np n => some (.natLit np n)
  | .strLit sp s => some (.strLit sp s)
  | .proj pu p s fi e => do
    let e' ← kExprRemapBVars bmap depth e
    some (.proj pu p s fi e')
  | .app f a => do
    let f' ← kExprRemapBVars bmap depth f
    let a' ← kExprRemapBVars bmap depth a
    some (.app f' a')
  | .lam t b => do
    let t' ← kExprRemapBVars bmap depth t
    let b' ← kExprRemapBVars bmap (depth + 1) b
    some (.lam t' b')
  | .forallE t b => do
    let t' ← kExprRemapBVars bmap depth t
    let b' ← kExprRemapBVars bmap (depth + 1) b
    some (.forallE t' b')
  | .letE t v b => do
    let t' ← kExprRemapBVars bmap depth t
    let v' ← kExprRemapBVars bmap depth v
    let b' ← kExprRemapBVars bmap (depth + 1) b
    some (.letE t' v' b')

def kExprListRemapBVars (bmap : Nat → Option Nat) (depth : Nat) : List KExpr → Option (List KExpr)
  | List.nil => some List.nil
  | x :: xs => do
    let x' ← kExprRemapBVars bmap depth x
    let xs' ← kExprListRemapBVars bmap depth xs
    some (x' :: xs')

def kExprArrRemapBVars (bmap : Nat → Option Nat) (depth : Nat) (xs : Array KExpr) :
    Option (Array KExpr) :=
  (kExprListRemapBVars bmap depth xs.toList).map List.toArray
end

/-- Peel a `KExpr` spine `(head, args)`. -/
def kSpineOf : KExpr → KExpr × Array KExpr
  | .app f a =>
    let (h, as) := kSpineOf f
    (h, as.push a)
  | e => (e, #[])

/-- Saturate a single `.head (.ind pos s fls)` applied to `args'` into `KExpr.ind pos s fls ps is`
when enough arguments are present, rejecting missing inductive/index metadata with `.internal`. -/
def saturateIndHead (kE : KEnv) (selfPos selfNparams : Nat) (selfNindices : Array Nat)
    (pos s : Nat) (fls : Array FLevel) (args' : Array KExpr) : Except Failure KExpr :=
  if pos == selfPos then
    match selfNindices[s]? with
    | some ni =>
      if selfNparams + ni ≤ args'.size then
        pure (kApps (.ind pos s fls (args'.extract 0 selfNparams)
            (args'.extract selfNparams (selfNparams + ni)))
          (args'.extract (selfNparams + ni) args'.size))
      else pure (kApps (.head (.ind pos s fls)) args')
    | none => throw .internal
  else
    match kE[pos]? with
    | some (.inductive kI) =>
      match kI.indices[s]? with
      | some idxs =>
        let np := kI.params.size
        let ni := idxs.size
        if np + ni ≤ args'.size then
          pure (kApps (.ind pos s fls (args'.extract 0 np) (args'.extract np (np + ni)))
            (args'.extract (np + ni) args'.size))
        else pure (kApps (.head (.ind pos s fls)) args')
      | none => throw .internal
    | _ => throw .internal

mutual
/-- Total saturation of all `.head (.ind pos s fls)` applications (both predecessor `pos < kE.size`
and `selfPos`) into `KExpr.ind pos s fls ps is` so `Check.lean`'s syntactic `PosFieldType` sees
saturated `.ind` nodes everywhere. Throws `.internal` on missing inductive/sort metadata. -/
def saturateAllInds (kE : KEnv) (selfPos selfNparams : Nat) (selfNindices : Array Nat)
    (e : KExpr) : Except Failure KExpr :=
  match e with
  | .app f a => do
    let a' ← saturateAllInds kE selfPos selfNparams selfNindices a
    saturateApp kE selfPos selfNparams selfNindices f (a' :: List.nil)
  | .head (.ind pos s fls) =>
    saturateIndHead kE selfPos selfNparams selfNindices pos s fls #[]
  | .ind p s ls ps is => do
    have := array_sizeOf_toList_lt ps
    have := array_sizeOf_toList_lt is
    let ps' ← saturateAllIndsList kE selfPos selfNparams selfNindices ps.toList
    let is' ← saturateAllIndsList kE selfPos selfNparams selfNindices is.toList
    pure (.ind p s ls ps'.toArray is'.toArray)
  | .ctor p s c ls ps fds recFds => do
    have := array_sizeOf_toList_lt ps
    have := array_sizeOf_toList_lt fds
    have := array_sizeOf_toList_lt recFds
    let ps' ← saturateAllIndsList kE selfPos selfNparams selfNindices ps.toList
    let fds' ← saturateAllIndsList kE selfPos selfNparams selfNindices fds.toList
    let recFds' ← saturateAllIndsList kE selfPos selfNparams selfNindices recFds.toList
    pure (.ctor p s c ls ps'.toArray fds'.toArray recFds'.toArray)
  | .recr p s ls l ps ms mins is maj => do
    have := array_sizeOf_toList_lt ps
    have := array_sizeOf_toList_lt ms
    have := array_sizeOf_toList_lt mins
    have := array_sizeOf_toList_lt is
    let ps' ← saturateAllIndsList kE selfPos selfNparams selfNindices ps.toList
    let ms' ← saturateAllIndsList kE selfPos selfNparams selfNindices ms.toList
    let mins' ← saturateAllIndsList kE selfPos selfNparams selfNindices mins.toList
    let is' ← saturateAllIndsList kE selfPos selfNparams selfNindices is.toList
    let maj' ← saturateAllInds kE selfPos selfNparams selfNindices maj
    pure (.recr p s ls l ps'.toArray ms'.toArray mins'.toArray is'.toArray maj')
  | .quot p l α r => do
    let α' ← saturateAllInds kE selfPos selfNparams selfNindices α
    let r' ← saturateAllInds kE selfPos selfNparams selfNindices r
    pure (.quot p l α' r')
  | .quotMk p l α r a => do
    let α' ← saturateAllInds kE selfPos selfNparams selfNindices α
    let r' ← saturateAllInds kE selfPos selfNparams selfNindices r
    let a' ← saturateAllInds kE selfPos selfNparams selfNindices a
    pure (.quotMk p l α' r' a')
  | .quotLift p l1 l2 α r β f h a => do
    let α' ← saturateAllInds kE selfPos selfNparams selfNindices α
    let r' ← saturateAllInds kE selfPos selfNparams selfNindices r
    let β' ← saturateAllInds kE selfPos selfNparams selfNindices β
    let f' ← saturateAllInds kE selfPos selfNparams selfNindices f
    let h' ← saturateAllInds kE selfPos selfNparams selfNindices h
    let a' ← saturateAllInds kE selfPos selfNparams selfNindices a
    pure (.quotLift p l1 l2 α' r' β' f' h' a')
  | .quotInd p l α r β f a => do
    let α' ← saturateAllInds kE selfPos selfNparams selfNindices α
    let r' ← saturateAllInds kE selfPos selfNparams selfNindices r
    let β' ← saturateAllInds kE selfPos selfNparams selfNindices β
    let f' ← saturateAllInds kE selfPos selfNparams selfNindices f
    let a' ← saturateAllInds kE selfPos selfNparams selfNindices a
    pure (.quotInd p l α' r' β' f' a')
  | .proj pu p s fi e => do
    let e' ← saturateAllInds kE selfPos selfNparams selfNindices e
    pure (.proj pu p s fi e')
  | .lam t b => do
    let t' ← saturateAllInds kE selfPos selfNparams selfNindices t
    let b' ← saturateAllInds kE selfPos selfNparams selfNindices b
    pure (.lam t' b')
  | .forallE t b => do
    let t' ← saturateAllInds kE selfPos selfNparams selfNindices t
    let b' ← saturateAllInds kE selfPos selfNparams selfNindices b
    pure (.forallE t' b')
  | .letE t v b => do
    let t' ← saturateAllInds kE selfPos selfNparams selfNindices t
    let v' ← saturateAllInds kE selfPos selfNparams selfNindices v
    let b' ← saturateAllInds kE selfPos selfNparams selfNindices b
    pure (.letE t' v' b')
  | e => pure e
termination_by 2 * sizeOf e

def saturateApp (kE : KEnv) (selfPos selfNparams : Nat) (selfNindices : Array Nat)
    (e : KExpr) (args : List KExpr) : Except Failure KExpr :=
  match e with
  | .app f a => do
    let a' ← saturateAllInds kE selfPos selfNparams selfNindices a
    saturateApp kE selfPos selfNparams selfNindices f (a' :: args)
  | .head (.ind pos s fls) =>
    saturateIndHead kE selfPos selfNparams selfNindices pos s fls args.toArray
  | h => do
    let h' ← saturateAllInds kE selfPos selfNparams selfNindices h
    pure (kApps h' args.toArray)
termination_by 2 * sizeOf e + 1

def saturateAllIndsList (kE : KEnv) (selfPos selfNparams : Nat) (selfNindices : Array Nat)
    (es : List KExpr) : Except Failure (List KExpr) :=
  match es with
  | List.nil => pure List.nil
  | x :: xs => do
    let x' ← saturateAllInds kE selfPos selfNparams selfNindices x
    let xs' ← saturateAllIndsList kE selfPos selfNparams selfNindices xs
    pure (x' :: xs')
termination_by 2 * sizeOf es
end

/-- Map source field context `(P ++ fields[0..leanPos-1])` to ordinary-field context `(P ++ ords[0..targetOrdCount-1])`. -/
def mkOrdPosBVarMap (ordLeanPositions : Array Nat) (nparams leanPos targetOrdCount : Nat) :
    Nat → Option Nat := fun k =>
  if k < leanPos then
    let q := leanPos - 1 - k
    match ordLeanPositions.findIdx? (· == q) with
    | some o =>
      if o < targetOrdCount then some (targetOrdCount - 1 - o) else none
    | none => none
  else
    let p := k - leanPos
    if p < nparams then some (targetOrdCount + p) else none

/-- Map auxiliary source field context `(P ++ auxFields[0..o-1])` to canonical `ctxF = (P ++ auxFieldTele)`
(length `nparams + nTot`), using `toMetaA : leanPos → metaPos`. -/
def mkAuxFieldBVarMap (toMetaA : Array Nat) (nparams o nTot : Nat) : Nat → Option Nat := fun k =>
  if k < o then
    let q := o - 1 - k
    match toMetaA[q]? with
    | some m => if m < nTot then some (nTot - 1 - m) else none
    | none => none
  else
    let p := k - o
    if p < nparams then some (nTot + p) else none

/-- Cold-path fuel-exhaustion discriminator: when a bounded evaluator or checker call fails,
probing with larger fuel (`fuel * 4 + 256`) distinguishes resource exhaustion
(`.decline .unreducedOccurrence`) from a genuinely malformed input (`rejectErr`).
Never called on accepted declarations. -/
@[inline] def failOrFuelExhausted (fuel : Nat) (rejectErr : Failure) (retry : Nat → Bool) : Failure :=
  if retry (fuel * 4 + 256) then .decline .unreducedOccurrence else rejectErr

/-- Infer the sort universe level `u` of `ty` in `kE` at `(ℓ, vctx)` under `vs`. -/
def inferFieldSort (kE : KEnv) (ka : KAccel) (ℓ fuel : Nat) (vctx : VCtx)
    (vs : List Val) (ty : KExpr) (st : Store) : Except Failure (FLevel × Store) := do
  let ρ := VEnv.mk (FLevel.params ℓ) vs
  let some (tTy, st1) := inferM kE ka ℓ fuel vctx ty ρ st
    | throw (failOrFuelExhausted fuel (.reject .shape) fun f =>
        (inferM kE ka ℓ f vctx ty ρ Store.empty).isSome)
  let some (.sort u, st2) := whnfM kE ka ℓ fuel true vctx tTy st1
    | throw (failOrFuelExhausted fuel (.reject .shape) fun f =>
        match whnfM kE ka ℓ f true vctx tTy Store.empty with
        | some (.sort _, _) => true | _ => false)
  pure (u, st2)

/-- Translated auxiliary view data for `buildFTempEnv` and `KAuxSort` assembly. -/
structure AuxKSpec where
  containerPos : Nat
  sort : Nat
  levels : Array FLevel
  /-- Container parameter arguments translated in `F_primary` (for typing dropped `ds` and `F_temp` formers). -/
  paramsInF : Array KExpr
  /-- Container parameter arguments translated with `selfPos` normalized (for `KAuxSort.params`). -/
  paramsForKI : Array KExpr
  nindices : Nat
  level : FLevel

/-- Push primary family formers `s, s+1, ...` as opaque `.axiom` entries extending `kECur`. -/
def pushPrimaryFormersF (fuel : Nat) (ka : KAccel) (ℓ : Nat)
    (kParams : Array KExpr) (kIndices : Array (Array KExpr)) (blockLevel : FLevel) (p0 : Nat) :
    Nat → List Export.InductiveType → KEnv → Std.HashMap Name KBinding →
    Except Failure (KEnv × Std.HashMap Name KBinding)
  | _, List.nil, kECur, tabCur => pure (kECur, tabCur)
  | s, ty :: rest, kECur, tabCur => do
    let some idxTele := kIndices[s]? | throw .internal
    let formerTy := kPiTele kParams (kPiTele idxTele (.sort blockLevel))
    let some kENext := checkDecl fuel kECur (KDecl.axiom ℓ formerTy) ka
      | throw (failOrFuelExhausted fuel (.reject .shape) fun f =>
          (checkDecl f kECur (KDecl.axiom ℓ formerTy) ka).isSome)
    pushPrimaryFormersF fuel ka ℓ kParams kIndices blockLevel p0 (s + 1) rest kENext
      (tabCur.insert ty.name (.const (p0 + s) ℓ))

/-- Evaluate a checked parameter telescope `kParams` in `(kE, ka)` to obtain `(pCtx, pVs, st)`. -/
def evalParamTeleInEnv (kE : KEnv) (ka : KAccel) (ℓ fuel : Nat) :
    Nat → List KExpr → VCtx → List Val → Store → Except Failure (VCtx × List Val × Store)
  | _, List.nil, ctx, vs, s => pure (ctx, vs, s)
  | p, pty :: rest, ctx, vs, s => do
    let some (vpty, s1) := evalM kE ka ℓ fuel pty (VEnv.mk (FLevel.params ℓ) vs) s
      | throw (failOrFuelExhausted fuel (.reject .shape) fun f =>
          (evalM kE ka ℓ f pty (VEnv.mk (FLevel.params ℓ) vs) Store.empty).isSome)
    evalParamTeleInEnv kE ka ℓ fuel (p + 1) rest (ctx.push vpty)
      (Val.neutral (.var p) List.nil :: vs) s1

/-- Check every dropped container parameter `d_j ∈ paramsInF` at the earlier container's
instantiated parameter telescope `containerParams` in family-only world `F` (`stFPrimary`, §6). -/
def checkDroppedArgsInF (kE : KEnv) (ka : KAccel) (ℓ fuel : Nat)
    (pCtxF : VCtx) (pVsF : List Val) (auxFls : Array FLevel) :
    List (KExpr × KExpr) → List Val → Store → Except Failure Store
  | List.nil, _, s => pure s
  | (expParamTy, kArg) :: rest, vDs, s => do
    let some (vExpSort, s0) := inferM kE ka ℓ fuel pCtxF expParamTy (VEnv.mk auxFls vDs) s
      | throw (failOrFuelExhausted fuel (.reject .shape) fun f =>
          (inferM kE ka ℓ f pCtxF expParamTy (VEnv.mk auxFls vDs) Store.empty).isSome)
    let some (.sort _, s0b) := whnfM kE ka ℓ fuel true pCtxF vExpSort s0
      | throw (failOrFuelExhausted fuel (.reject .shape) fun f =>
          match whnfM kE ka ℓ f true pCtxF vExpSort Store.empty with
          | some (.sort _, _) => true | _ => false)
    let some (vExpTy, s1) := evalM kE ka ℓ fuel expParamTy (VEnv.mk auxFls vDs) s0b
      | throw (failOrFuelExhausted fuel (.reject .shape) fun f =>
          (evalM kE ka ℓ f expParamTy (VEnv.mk auxFls vDs) Store.empty).isSome)
    let some (vInfTy, s2) := inferM kE ka ℓ fuel pCtxF kArg (VEnv.mk (FLevel.params ℓ) pVsF) s1
      | throw (failOrFuelExhausted fuel (.reject .shape) fun f =>
          (inferM kE ka ℓ f pCtxF kArg (VEnv.mk (FLevel.params ℓ) pVsF) Store.empty).isSome)
    let (eqOk, s3) := convM kE ka ℓ fuel pCtxF vInfTy vExpTy s2
    unless eqOk do
      if s3.hitFuel then throw (.decline .unreducedOccurrence)
      else throw (failOrFuelExhausted fuel (.reject .shape) fun f =>
        (convM kE ka ℓ f pCtxF vInfTy vExpTy Store.empty).1)
    let some (vArg, s4) := evalM kE ka ℓ fuel kArg (VEnv.mk (FLevel.params ℓ) pVsF) s3
      | throw (failOrFuelExhausted fuel (.reject .shape) fun f =>
          (evalM kE ka ℓ f kArg (VEnv.mk (FLevel.params ℓ) pVsF) Store.empty).isSome)
    checkDroppedArgsInF kE ka ℓ fuel pCtxF pVsF auxFls rest (vArg :: vDs) s4

/-- Translate raw container parameters `ds` in both `stFPrimary` (for `F` typing) and `st` with
`selfSorts` + `saturateAllInds` (for `KAuxSort.params`). -/
def translateAuxParams (st stFPrimary : RawState) (lps : List Name) (selfSorts : List (Name × Nat × Nat))
    (p0 nparams : Nat) (nindicesArr : Array Nat) :
    List Export.Expr → Array KExpr → Array KExpr → Except Failure (Array KExpr × Array KExpr)
  | List.nil, accF, accKI => pure (accF, accKI)
  | d :: rest, accF, accKI => do
    let kdF ← translateExportExpr stFPrimary lps List.nil false none nparams d
    let kdKI0 ← translateExportExpr st lps selfSorts true none nparams d
    let kdKI ← saturateAllInds st.kE p0 nparams nindicesArr kdKI0
    translateAuxParams st stFPrimary lps selfSorts p0 nparams nindicesArr rest
      (accF.push kdF) (accKI.push kdKI)

/-- Push specialized auxiliary formers `a, a+1, ...` as opaque `.axiom` entries extending `kECur`
after typing every dropped container argument `ds` in `stFPrimary` (`F`, §6). -/
def pushAuxFormersFTemp (st stFPrimary : RawState) (lps : List Name) (selfSorts : List (Name × Nat × Nat))
    (p0 numPrim nparams : Nat) (kParams : Array KExpr) (nindicesArr : Array Nat)
    (pCtxF : VCtx) (pVsF : List Val) :
    Nat → List RawAuxKey → KEnv → Std.HashMap Name KBinding → Store → Array AuxKSpec →
    Except Failure (RawState × Array AuxKSpec)
  | _, List.nil, kECur, tabFtemp, _, specs =>
    pure ({ st with kE := kECur, table := tabFtemp }, specs)
  | a, key :: rest, kECur, tabFtemp, fSt, specs => do
    let ℓ := lps.length
    let some (KEntry.inductive kIa) := st.kE[key.containerPos]? | throw .internal
    let some idxTeleA := kIa.indices[key.sort]? | throw .internal
    let auxFls ← translateExportLevels lps key.levels
    unless auxFls.size == kIa.nlevels && key.params.length == kIa.params.size do
      throw (.reject .arity)
    let (paramsInF, paramsForKI) ←
      translateAuxParams st stFPrimary lps selfSorts p0 nparams nindicesArr key.params #[] #[]
    let fSt' ← checkDroppedArgsInF stFPrimary.kE stFPrimary.ka ℓ st.fuel pCtxF pVsF auxFls
      (kIa.params.toList.zip paramsInF.toList) List.nil fSt
    let specIdxTele := idxTeleA.mapIdx fun j ix => ix.instSubst auxFls paramsInF j
    let auxLvl := kIa.level.inst auxFls
    let auxFormerTy := kPiTele kParams (kPiTele specIdxTele (.sort auxLvl))
    let some kENext := checkDecl st.fuel kECur (KDecl.axiom ℓ auxFormerTy) st.ka
      | throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
          (checkDecl f kECur (KDecl.axiom ℓ auxFormerTy) st.ka).isSome)
    let spec : AuxKSpec := {
      containerPos := key.containerPos
      sort := key.sort
      levels := auxFls
      paramsInF
      paramsForKI
      nindices := idxTeleA.size
      level := auxLvl
    }
    pushAuxFormersFTemp st stFPrimary lps selfSorts p0 numPrim nparams kParams nindicesArr
      pCtxF pVsF (a + 1) rest kENext
      (tabFtemp.insert (auxPlaceholderName a) (.const (p0 + numPrim + a) ℓ))
      fSt' (specs.push spec)

/-- Push the `m` primary family formers and `N` specialized auxiliary family formers as opaque
`KEntry.axiom` declarations extending predecessor `st.kE`, creating the certified family-only
world `F_temp` (`ideas/inductive-admission.md` §§5–6) with zero new constructors, recursors,
projections, K, or structure-η. Also checks every dropped container parameter `ds` against the
earlier container's instantiated parameter telescope in `F`. -/
def buildFTempEnv (st : RawState) (first : Export.InductiveType)
    (kParams : Array KExpr) (kIndices : Array (Array KExpr)) (blockLevel : FLevel)
    (types : List Export.InductiveType) (auxQueue : Array RawAuxKey) :
    Except Failure (RawState × RawState × Array AuxKSpec) := do
  let lps := first.levelParams
  let ℓ := lps.length
  let nparams := first.numParams
  let p0 := st.kE.size
  let sortNames := types.map (·.name)
  let nindicesArr := kIndices.map Array.size
  let selfSorts : List (Name × Nat × Nat) :=
    sortNames.zipIdx.map fun (nm, s) => (nm, p0, s)
  let (kEF, tabF) ←
    pushPrimaryFormersF st.fuel st.ka ℓ kParams kIndices blockLevel p0 0 types st.kE st.table
  let stFPrimary : RawState := { st with kE := kEF, table := tabF }
  let (pCtxF, pVsF, fSt) ←
    evalParamTeleInEnv stFPrimary.kE stFPrimary.ka ℓ st.fuel 0 kParams.toList VCtx.empty List.nil Store.empty
  let (stFtemp, auxKSpecs) ←
    pushAuxFormersFTemp st stFPrimary lps selfSorts p0 types.length nparams kParams nindicesArr
      pCtxF pVsF 0 auxQueue.toList kEF tabF fSt #[]
  pure (stFPrimary, stFtemp, auxKSpecs)

/-- Single syntactic head β/ζ/δ step on a `KExpr` in `stFtemp` (leaving arguments, domains, and
annotations unreduced, matching stock's substitution-based positivity WHNF). -/
def kExprHeadStepFTemp (kE : KEnv) (ℓ depth : Nat) (e : KExpr) : Option KExpr :=
  match e with
  | .letE _ v b => some (KExpr.subst1At ℓ depth v b)
  | .const pos fls =>
    match kE[pos]? with
    | some (.«def» nlevels _ val _) =>
      if fls.size == nlevels then some ((val.instSubst fls #[] 0).lift 0 depth) else none
    | _ => none
  | .app _ _ =>
    let (hd, args) := kSpineOf e
    match hd with
    | .lam _ b =>
      match args[0]? with
      | some a0 => some (kApps (KExpr.subst1At ℓ depth a0 b) (args.extract 1 args.size))
      | none => none
    | .letE _ v b =>
      some (kApps (KExpr.subst1At ℓ depth v b) args)
    | .const pos fls =>
      match kE[pos]? with
      | some (.«def» nlevels _ val _) =>
        if fls.size == nlevels then
          some (kApps ((val.instSubst fls #[] 0).lift 0 depth) args)
        else none
      | _ => none
    | _ => none
  | _ => none

/-- Result of classifying a single constructor field in `F_temp` (`ideas/inductive-admission.md` §5). -/
inductive FieldClass where
  /-- Syntactically active-free and rec-independent ordinary field (fast path §5.1). -/
  | ordinaryFast
  /-- Active-free and rec-independent ordinary field obtained by certified full kernel WHNF in `F_temp`
  (with reabstracted peeled binders `Π xs, kw`, §5.3). -/
  | ordinaryWhnf (kClean : KExpr)
  /-- Strictly positive recursive field `Π xs, target.{ps} P qIdxs` certified in `F_temp` (§5.5). -/
  | recursive (xs : Array KExpr) (target : Sum Nat Nat) (qIdxs : Array KExpr)

/-- Inner positivity WHNF loop for `classifyFieldInFTemp`. Operates on the syntactic term `kCur`
first (testing occurrence/rec-independence on exposed `Π` domains BEFORE annotation stripping and
on exposed active-head indices WITHOUT β/ζ-reducing arguments), stepping head β/ζ/δ syntactically
and delegating ι/proj/quot heads to `evalM`+`whnfM`+`quoteM`, and certifying the final result
with `convM` in `stFtemp`. -/
def classifyFieldLoop (stFtemp : RawState) (kg : KGadgets)
    (p0 numPrim ℓ nparams leanPos : Nat)
    (primNindices auxNindices : Array Nat) (earlierRec : List Nat)
    (fieldCtx : VCtx) (fieldVs : List Val) (vFieldFtemp : Val) :
    Nat → Array KExpr → VCtx → List Val → KExpr → Store → Except Failure (FieldClass × Store)
  | 0, _, _, _, _, _ => throw (.decline .unreducedOccurrence)
  | fuel + 1, xs, curCtx, curVs, kCur, s => do
    -- §5.3 Active-free term: require rec-independence, reabstract `xs`, certify `orig ≡ Π xs, kCur` in `F_temp`.
    if !kExprHasActiveFrom p0 kCur then
      unless kExprIndepOfRec leanPos earlierRec xs.size kCur do
        throw (.reject .positivity)
      let kClean := kPiTele xs kCur
      let some (vCleanSort, sC0) := inferM stFtemp.kE stFtemp.ka ℓ stFtemp.fuel fieldCtx kClean
          (VEnv.mk (FLevel.params ℓ) fieldVs) s
        | throw (failOrFuelExhausted stFtemp.fuel (.reject .positivity) fun f =>
            (inferM stFtemp.kE stFtemp.ka ℓ f fieldCtx kClean
              (VEnv.mk (FLevel.params ℓ) fieldVs) Store.empty).isSome)
      let some (.sort _, sC1) := whnfM stFtemp.kE stFtemp.ka ℓ stFtemp.fuel true fieldCtx vCleanSort sC0
        | throw (failOrFuelExhausted stFtemp.fuel (.reject .positivity) fun f =>
            match whnfM stFtemp.kE stFtemp.ka ℓ f true fieldCtx vCleanSort Store.empty with
            | some (.sort _, _) => true | _ => false)
      let some (vClean, sC) := evalM stFtemp.kE stFtemp.ka ℓ stFtemp.fuel kClean
          (VEnv.mk (FLevel.params ℓ) fieldVs) sC1
        | throw (failOrFuelExhausted stFtemp.fuel (.reject .positivity) fun f =>
            (evalM stFtemp.kE stFtemp.ka ℓ f kClean
              (VEnv.mk (FLevel.params ℓ) fieldVs) Store.empty).isSome)
      let (eqOk, sD) := convM stFtemp.kE stFtemp.ka ℓ stFtemp.fuel fieldCtx vFieldFtemp vClean sC
      unless eqOk do
        if sD.hitFuel then throw (.decline .unreducedOccurrence)
        else throw (failOrFuelExhausted stFtemp.fuel (.reject .positivity) fun f =>
          (convM stFtemp.kE stFtemp.ka ℓ f fieldCtx vFieldFtemp vClean Store.empty).1)
      return (.ordinaryWhnf kClean, sD)
    match kCur with
    -- §5.4 Pi binder: test unreduced domain BEFORE annotation stripping; then bind `unannotated`.
    | .forallE dom body =>
      unless !kExprHasActiveFrom p0 dom && kExprIndepOfRec leanPos earlierRec xs.size dom do
        throw (.reject .positivity)
      let kDom := unannotatedK kg dom
      let some (vDom, sC) := evalM stFtemp.kE stFtemp.ka ℓ stFtemp.fuel kDom
          (VEnv.mk (FLevel.params ℓ) curVs) s
        | throw (failOrFuelExhausted stFtemp.fuel (.reject .positivity) fun f =>
            (evalM stFtemp.kE stFtemp.ka ℓ f kDom
              (VEnv.mk (FLevel.params ℓ) curVs) Store.empty).isSome)
      classifyFieldLoop stFtemp kg p0 numPrim ℓ nparams leanPos primNindices auxNindices earlierRec
        fieldCtx fieldVs vFieldFtemp fuel (xs.push kDom) (curCtx.push vDom)
        (Val.neutral (.var curCtx.size) List.nil :: curVs) body sC
    | _ =>
      -- §5.5 Recursive leaf: active head `H.{ps} P i_1..i_r` with unreduced active-free, rec-independent indices.
      let (hd, kArgs) := kSpineOf kCur
      match hd with
      | .const targetPos fls =>
        if targetPos ≥ p0 then
          unless fls == FLevel.params ℓ do
            throw (.reject .positivity)
          let rel := targetPos - p0
          let (target, expectedTargetNi) ←
            if rel < numPrim then
              match primNindices[rel]? with
              | some ni => pure (Sum.inl rel, ni)
              | none => throw (.reject .positivity)
            else
              let a := rel - numPrim
              match auxNindices[a]? with
              | some ni => pure (Sum.inr a, ni)
              | none => throw (.reject .positivity)
          unless kArgs.size == nparams + expectedTargetNi do
            throw (.reject .arity)
          let depth := nparams + leanPos + xs.size
          let paramsOk := (List.range nparams).all fun i =>
            kArgs[i]? == some (.bvar (depth - 1 - i))
          unless paramsOk do throw (.reject .positivity)
          let qIdxs := kArgs.extract nparams (nparams + expectedTargetNi)
          unless qIdxs.all (fun ix => !kExprHasActiveFrom p0 ix && kExprIndepOfRec leanPos earlierRec xs.size ix) do
            throw (.reject .positivity)
          let kRec := kPiTele xs (kApps (.const targetPos fls) kArgs)
          let some (vRecSort, sD0) := inferM stFtemp.kE stFtemp.ka ℓ stFtemp.fuel fieldCtx kRec
              (VEnv.mk (FLevel.params ℓ) fieldVs) s
            | throw (failOrFuelExhausted stFtemp.fuel (.reject .positivity) fun f =>
                (inferM stFtemp.kE stFtemp.ka ℓ f fieldCtx kRec
                  (VEnv.mk (FLevel.params ℓ) fieldVs) Store.empty).isSome)
          let some (.sort _, sD1) := whnfM stFtemp.kE stFtemp.ka ℓ stFtemp.fuel true fieldCtx vRecSort sD0
            | throw (failOrFuelExhausted stFtemp.fuel (.reject .positivity) fun f =>
                match whnfM stFtemp.kE stFtemp.ka ℓ f true fieldCtx vRecSort Store.empty with
                | some (.sort _, _) => true | _ => false)
          let some (vRec, sD) := evalM stFtemp.kE stFtemp.ka ℓ stFtemp.fuel kRec
              (VEnv.mk (FLevel.params ℓ) fieldVs) sD1
            | throw (failOrFuelExhausted stFtemp.fuel (.reject .positivity) fun f =>
                (evalM stFtemp.kE stFtemp.ka ℓ f kRec
                  (VEnv.mk (FLevel.params ℓ) fieldVs) Store.empty).isSome)
          let (eqOk, sE) := convM stFtemp.kE stFtemp.ka ℓ stFtemp.fuel fieldCtx vFieldFtemp vRec sD
          unless eqOk do
            if sE.hitFuel then throw (.decline .unreducedOccurrence)
            else throw (failOrFuelExhausted stFtemp.fuel (.reject .positivity) fun f =>
              (convM stFtemp.kE stFtemp.ka ℓ f fieldCtx vFieldFtemp vRec Store.empty).1)
          return (.recursive xs target qIdxs, sE)
        else
          -- Predecessor head: step syntactically if transparent `.def`, else full WHNF in `stFtemp`.
          match kExprHeadStepFTemp stFtemp.kE ℓ curCtx.size kCur with
          | some kNext =>
            classifyFieldLoop stFtemp kg p0 numPrim ℓ nparams leanPos primNindices auxNindices earlierRec
              fieldCtx fieldVs vFieldFtemp fuel xs curCtx curVs kNext s
          | none =>
            let some (vCur, sA) := evalM stFtemp.kE stFtemp.ka ℓ stFtemp.fuel kCur
                (VEnv.mk (FLevel.params ℓ) curVs) s
              | throw (failOrFuelExhausted stFtemp.fuel (.reject .positivity) fun f =>
                  (evalM stFtemp.kE stFtemp.ka ℓ f kCur
                    (VEnv.mk (FLevel.params ℓ) curVs) Store.empty).isSome)
            let some (w, sB) := whnfM stFtemp.kE stFtemp.ka ℓ stFtemp.fuel true curCtx vCur sA
              | throw (.decline .unreducedOccurrence)
            let some (kw, sC) := quoteM stFtemp.kE stFtemp.ka ℓ stFtemp.fuel curCtx w sB
              | throw (failOrFuelExhausted stFtemp.fuel (.reject .positivity) fun f =>
                  (quoteM stFtemp.kE stFtemp.ka ℓ f curCtx w Store.empty).isSome)
            if kw == kCur then throw (.reject .positivity)
            else
              classifyFieldLoop stFtemp kg p0 numPrim ℓ nparams leanPos primNindices auxNindices earlierRec
                fieldCtx fieldVs vFieldFtemp fuel xs curCtx curVs kw sC
      | _ =>
        match kExprHeadStepFTemp stFtemp.kE ℓ curCtx.size kCur with
        | some kNext =>
          classifyFieldLoop stFtemp kg p0 numPrim ℓ nparams leanPos primNindices auxNindices earlierRec
            fieldCtx fieldVs vFieldFtemp fuel xs curCtx curVs kNext s
        | none =>
          let some (vCur, sA) := evalM stFtemp.kE stFtemp.ka ℓ stFtemp.fuel kCur
              (VEnv.mk (FLevel.params ℓ) curVs) s
            | throw (failOrFuelExhausted stFtemp.fuel (.reject .positivity) fun f =>
                (evalM stFtemp.kE stFtemp.ka ℓ f kCur
                  (VEnv.mk (FLevel.params ℓ) curVs) Store.empty).isSome)
          let some (w, sB) := whnfM stFtemp.kE stFtemp.ka ℓ stFtemp.fuel true curCtx vCur sA
            | throw (.decline .unreducedOccurrence)
          let some (kw, sC) := quoteM stFtemp.kE stFtemp.ka ℓ stFtemp.fuel curCtx w sB
            | throw (failOrFuelExhausted stFtemp.fuel (.reject .positivity) fun f =>
                (quoteM stFtemp.kE stFtemp.ka ℓ f curCtx w Store.empty).isSome)
          if kw == kCur then throw (.reject .positivity)
          else
            classifyFieldLoop stFtemp kg p0 numPrim ℓ nparams leanPos primNindices auxNindices earlierRec
              fieldCtx fieldVs vFieldFtemp fuel xs curCtx curVs kw sC

/-- Classify one constructor field domain `fExprRepl` at `leanPos` (with `earlierRec` recursive field
positions) using the exact §5 algorithm: fast path when syntactically active-free and independent;
otherwise certified full kernel WHNF in family-only world `stFtemp` (`F_temp`). Never allocates
new nested views. -/
def classifyFieldInFTemp (stFtemp : RawState) (kg : KGadgets)
    (p0 numPrim ℓ nparams leanPos : Nat) (sortNames : List Name)
    (primNindices auxNindices : Array Nat) (earlierRec : List Nat)
    (fieldCtx : VCtx) (fieldVs : List Val) (fExprRepl : Export.Expr)
    (kFieldFtemp : KExpr) (vFieldFtemp : Val) (s0 : Store) :
    Except Failure (FieldClass × Store) := do
  -- §5.1 Fast path: syntactically active-free and independent of earlier recursive fields.
  if !hasOccActive sortNames fExprRepl && independentRec leanPos earlierRec 0 fExprRepl then
    return (.ordinaryFast, s0)
  -- §5.2 Certify that the field domain inhabits a sort in `F_temp`.
  let some (vSort, s1) := inferM stFtemp.kE stFtemp.ka ℓ stFtemp.fuel fieldCtx kFieldFtemp
      (VEnv.mk (FLevel.params ℓ) fieldVs) s0
    | throw (failOrFuelExhausted stFtemp.fuel (.reject .shape) fun f =>
        (inferM stFtemp.kE stFtemp.ka ℓ f fieldCtx kFieldFtemp
          (VEnv.mk (FLevel.params ℓ) fieldVs) Store.empty).isSome)
  let some (.sort _, s2) := whnfM stFtemp.kE stFtemp.ka ℓ stFtemp.fuel true fieldCtx vSort s1
    | throw (failOrFuelExhausted stFtemp.fuel (.reject .shape) fun f =>
        match whnfM stFtemp.kE stFtemp.ka ℓ f true fieldCtx vSort Store.empty with
        | some (.sort _, _) => true | _ => false)
  classifyFieldLoop stFtemp kg p0 numPrim ℓ nparams leanPos primNindices auxNindices earlierRec
    fieldCtx fieldVs vFieldFtemp stFtemp.fuel #[] fieldCtx fieldVs kFieldFtemp s2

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

/-- Direct recursor target dependencies of member `sNat` in the generated oriented rules of `kI`
(`ideas/inductive-admission.md` §§1, 10): every recursive field target of `sNat`'s constructors. -/
def KInductive.recDirectDeps (kI : KInductive) : Sum Nat Nat → List (Sum Nat Nat)
  | .inl s =>
    match kI.ctors[s]? with
    | some cs => cs.toList.flatMap fun kc => (kc.recursive.map (·.target)).toList
    | none => List.nil
  | .inr a =>
    match kI.auxSorts[a]? with
    | some kaux => kaux.ctors.toList.flatMap fun kac => kac.ihTarget.toList
    | none => List.nil

/-- Generated public recursor name for target `sNat` of block `(first, sortNames)`. -/
def recTargetName (first : Export.InductiveType) (sortNames : List Name) :
    Sum Nat Nat → Option Name
  | .inl s => (sortNames[s]?).map fun nm => Name.str nm "rec"
  | .inr a => some (Name.str first.name s!"rec_{a + 1}")

/-- Step 1 pre-analysis checks (`ideas/inductive-admission.md` §1): nonempty block, uniform safety
(rejecting mixed safety, declining uniformly unsafe blocks), duplicate-free shared universe
parameters, constructor list bijection, and duplicate-free supplied recursor names.
The `_nested` condition on submitted terms is enforced by the `TableOK` invariant (no `_nested`
name ever enters the table, and every submitted term resolves through the table). -/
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
      ty.isReflexive == first.isReflexive) do
    throw (.reject .shape)
  unless ctors.all (fun c =>
      c.levelParams == lps &&
      c.numParams == nparams) do
    throw (.reject .shape)
  unless recs.all (fun r =>
      r.levelParams.eraseDups.length == r.levelParams.length) do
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
closure against omitted recursor names on BOTH the generated oriented rules (`kI.recDirectDeps`)
and the submitted recursor signatures/rules. -/
def checkStep1IndPost (table : Std.HashMap Name KBinding) (first : Export.InductiveType)
    (kI : KInductive) (types : List Export.InductiveType) (recs : List Export.Recursor)
    (boundRecs : List (Name × Sum Nat Nat)) : Except Failure Unit := do
  let numNested := kI.auxSorts.size
  let allNames := allIndBlockNames types numNested
  checkFreshNames table allNames
  unless allNames.all (fun nm => !hasRootName "_nested" nm && !isReservedQuotName nm) do
    throw (.reject .shape)
  let sortNames := types.map (·.name)
  let genRecs := genRecNames types numNested
  let suppliedRecNames := recs.map (·.name)
  let omittedRecNames := genRecs.filter fun rn => !suppliedRecNames.contains rn
  unless recs.all (fun r =>
      genRecs.contains r.name &&
      !mentionsAnyName omittedRecNames r.type &&
      r.rules.all (fun rule => !mentionsAnyName omittedRecNames rule.rhs)) do
    throw (.reject .shape)
  unless boundRecs.all (fun (_, sNat) =>
      (kI.recDirectDeps sNat).all fun dep =>
        match recTargetName first sortNames dep with
        | some depName => suppliedRecNames.contains depName
        | none => false) do
    throw (.reject .shape)

/-- Step 2.1 (`ideas/inductive-admission.md` §2): peel the first former's `np` shared parameter
binders syntactically (no WHNF), verify their raw domains do not mention active block families,
translate in predecessor `E`, strip verified canonical annotation gadgets (`KGadgets`), and verify
the resulting parameter telescope is well-formed in `E`. -/
def extractFirstParams (st : RawState) (sortNames : List Name) (first : Export.InductiveType) :
    Except Failure (Array KExpr) := do
  let (paramExprs, _) ← takeForallsDirect first.numParams first.type
  unless paramExprs.all (fun d => !hasOcc sortNames d) do
    throw (.reject .positivity)
  let kg := KGadgets.detect st.table st.kE
  let kParamsList ← translateParamsInE st first.levelParams (some kg) 0 paramExprs.toList
  let kParams := kParamsList.toArray
  unless checkKClosedType st.fuel st.kE st.ka first.levelParams.length
      (kPiTele kParams (.sort .zero)) do
    throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
      checkKClosedType f st.kE st.ka first.levelParams.length (kPiTele kParams (.sort .zero)))
  pure kParams

/-- Step 2.4 (`ideas/inductive-admission.md` §2): every original constructor begins with `np`
literal `Π`s whose written parameter domains do not mention active block families, resolve,
inhabit sorts, and convert to the shared parameter telescope `P` in predecessor `E` (never `F`). -/
def checkStep2CtorParams (st : RawState) (sortNames lps : List Name) (nparams : Nat)
    (kParams : Array KExpr) :
    List Export.Constructor → Except Failure Unit
  | List.nil => pure ()
  | ctor :: rest => do
    let (cParamExprs, _) ← takeForallsDirect nparams ctor.type
    unless cParamExprs.all (fun d => !hasOcc sortNames d) do
      throw (.reject .positivity)
    let cParamsList ← translateParamsInE st lps none 0 cParamExprs.toList
    let cParams := cParamsList.toArray
    if cParams != kParams then
      let kCTele := kPiTele cParams (.sort .zero)
      let kPTele := kPiTele kParams (.sort .zero)
      let some (s1V, st1) := inferM st.kE st.ka lps.length st.fuel VCtx.empty kCTele
          (VEnv.mk (FLevel.params lps.length) List.nil) Store.empty
        | throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
            (inferM st.kE st.ka lps.length f VCtx.empty kCTele
              (VEnv.mk (FLevel.params lps.length) List.nil) Store.empty).isSome)
      let some (.sort _, st2) := whnfM st.kE st.ka lps.length st.fuel true VCtx.empty s1V st1
        | throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
            match whnfM st.kE st.ka lps.length f true VCtx.empty s1V Store.empty with
            | some (.sort _, _) => true | _ => false)
      let some (s2V, st3) := inferM st.kE st.ka lps.length st.fuel VCtx.empty kPTele
          (VEnv.mk (FLevel.params lps.length) List.nil) st2
        | throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
            (inferM st.kE st.ka lps.length f VCtx.empty kPTele
              (VEnv.mk (FLevel.params lps.length) List.nil) Store.empty).isSome)
      let some (.sort _, st4) := whnfM st.kE st.ka lps.length st.fuel true VCtx.empty s2V st3
        | throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
            match whnfM st.kE st.ka lps.length f true VCtx.empty s2V Store.empty with
            | some (.sort _, _) => true | _ => false)
      let some (v1, st5) := evalM st.kE st.ka lps.length st.fuel kCTele
          (VEnv.mk (FLevel.params lps.length) List.nil) st4
        | throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
            (evalM st.kE st.ka lps.length f kCTele
              (VEnv.mk (FLevel.params lps.length) List.nil) Store.empty).isSome)
      let some (v2, st6) := evalM st.kE st.ka lps.length st.fuel kPTele
          (VEnv.mk (FLevel.params lps.length) List.nil) st5
        | throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
            (evalM st.kE st.ka lps.length f kPTele
              (VEnv.mk (FLevel.params lps.length) List.nil) Store.empty).isSome)
      let (eqOk, st7) := convM st.kE st.ka lps.length st.fuel VCtx.empty v1 v2 st6
      unless eqOk do
        if st7.hitFuel then throw (.decline .unreducedOccurrence)
        else throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
          (convM st.kE st.ka lps.length f VCtx.empty v1 v2 Store.empty).1)
    checkStep2CtorParams st sortNames lps nparams kParams rest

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
    | throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
        (evalM st.kE st.ka ℓ f kTy (VEnv.mk (FLevel.params ℓ) List.nil) Store.empty).isSome)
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
      let some (vDom, s2) := evalM st.kE st.ka ℓ st.fuel dom ρ sCur
        | throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
            (evalM st.kE st.ka ℓ f dom ρ Store.empty).isSome)
      let (eqOk, s3) := convM st.kE st.ka ℓ st.fuel curCtx vDom vp s2
      sCur := s3
      unless eqOk do
        if s3.hitFuel then throw (.decline .unreducedOccurrence)
        else throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
          (convM st.kE st.ka ℓ f curCtx vDom vp Store.empty).1)
    let some (vNext, s4) := evalM st.kE st.ka ℓ st.fuel body (ρ.push (.neutral (.var p) List.nil)) sCur
      | throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
          (evalM st.kE st.ka ℓ f body (ρ.push (.neutral (.var p) List.nil)) Store.empty).isSome)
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
        | none => throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
            (evalM st.kE st.ka ℓ f dom ρ Store.empty).isSome)
        | some (vDom, s2) =>
          match quoteM st.kE st.ka ℓ st.fuel cCtx vDom s2 with
          | none => throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
              (quoteM st.kE st.ka ℓ f cCtx vDom Store.empty).isSome)
          | some (kIdxRaw, s3) =>
            match evalM st.kE st.ka ℓ st.fuel body (ρ.push (.neutral (.var cCtx.size) List.nil)) s3 with
            | none => throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
                (evalM st.kE st.ka ℓ f body (ρ.push (.neutral (.var cCtx.size) List.nil)) Store.empty).isSome)
            | some (vNext, s4) =>
              peelIndices fuel (cCtx.push vDom) vNext (acc.push (unannotatedK kg kIdxRaw)) s4
      | some (.sort fl, s1) => pure (acc, fl, s1)
      | some (_, _) => throw (.reject .shape)
  peelIndices st.fuel curCtx vCur #[] sCur

/-- Build the retained installed public source syntax (`StoredIndSource`) for an admitted
inductive block (`ideas/inductive-admission.md` §6). -/
def buildStoredIndSource (first : Export.InductiveType) (numNested : Nat)
    (types : List Export.InductiveType) (ctors : List Export.Constructor) : StoredIndSource :=
  let formerTypes := (types.map (·.type)).toArray
  let ctorArrs := (types.map fun ty =>
    (ty.ctors.map fun cn =>
      match ctors.find? (·.name == cn) with
      | some c => (cn, c.type)
      | none => (cn, .sort .zero)).toArray).toArray
  { levelParams := first.levelParams
    numParams := first.numParams
    numNested
    all := types.map (·.name)
    formerTypes
    ctors := ctorArrs }

/-- Step 2.2–2.3 (`ideas/inductive-admission.md` §2): evaluate shared `kParams` in predecessor `E`,
check each former `ty.type` is a closed type in `E`, peel its `nparams` shared params and index
telescope via full kernel WHNF (`whnfPeelFormer`), verify index counts and common result level. -/
def peelAllFormersInE (st : RawState) (first : Export.InductiveType) (kParams : Array KExpr)
    (types : List Export.InductiveType) :
    Except Failure (Array (Array KExpr) × FLevel × List Val × VCtx × Store) := do
  let lps := first.levelParams
  let nparams := first.numParams
  let kg := KGadgets.detect st.table st.kE
  let mut pVs : List Val := List.nil
  let mut pCtx : VCtx := VCtx.empty
  let mut vParams : Array Val := #[]
  let mut inferSt : Store := Store.empty
  for p in [:nparams] do
    let some pty := kParams[p]? | throw .internal
    let some (vpty, st1) := evalM st.kE st.ka lps.length st.fuel pty
        (VEnv.mk (FLevel.params lps.length) pVs) inferSt
      | throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
          (evalM st.kE st.ka lps.length f pty (VEnv.mk (FLevel.params lps.length) pVs) Store.empty).isSome)
    inferSt := st1
    pCtx := pCtx.push vpty
    vParams := vParams.push vpty
    pVs := Val.neutral (.var p) List.nil :: pVs
  let mut kIndices : Array (Array KExpr) := #[]
  let mut blockLevel? : Option FLevel := none
  for (ty, s) in types.zipIdx do
    let kTy ← translateExportExpr st lps List.nil false none 0 ty.type
    unless checkKClosedType st.fuel st.kE st.ka lps.length kTy do
      throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
        checkKClosedType f st.kE st.ka lps.length kTy)
    let (kIdxs, fl, stNext) ← whnfPeelFormer st kg lps.length nparams vParams (s == 0) kTy inferSt
    inferSt := stNext
    unless kIdxs.size == ty.numIndices do throw (.reject .arity)
    match blockLevel? with
    | none => blockLevel? := some fl
    | some fl0 =>
      unless kLevelEq lps.length fl fl0 do throw (.reject .shape)
    kIndices := kIndices.push kIdxs
  let some blockLevel := blockLevel? | throw .internal
  pure (kIndices, blockLevel, pVs, pCtx, inferSt)

/-- Remap and saturate a list of `KExpr`s with `bmap` (at depth `d0 + i` for element `i`). -/
def remapSaturateTele (kE : KEnv) (p0 nparams : Nat) (primNindices : Array Nat)
    (bmap : Nat → Option Nat) : Nat → List KExpr → Array KExpr → Except Failure (Array KExpr)
  | _, List.nil, acc => pure acc
  | j, xj :: rest, acc => do
    let some xj' := kExprRemapBVars bmap j xj | throw (.reject .positivity)
    let xjSat ← saturateAllInds kE p0 nparams primNindices xj'
    remapSaturateTele kE p0 nparams primNindices bmap (j + 1) rest (acc.push xjSat)

/-- Remap and saturate a list of `KExpr`s with `bmap` at fixed depth `d`. -/
def remapSaturateAt (kE : KEnv) (p0 nparams : Nat) (primNindices : Array Nat)
    (bmap : Nat → Option Nat) (d : Nat) : List KExpr → Array KExpr → Except Failure (Array KExpr)
  | List.nil, acc => pure acc
  | ix :: rest, acc => do
    let some ix' := kExprRemapBVars bmap d ix | throw (.reject .positivity)
    let ixSat ← saturateAllInds kE p0 nparams primNindices ix'
    remapSaturateAt kE p0 nparams primNindices bmap d rest (acc.push ixSat)

/-- Thin accumulated primary recursive field specifications into `ordCtx` (`nf = ordFields.size`). -/
def thinPrimRecFields (kE : KEnv) (p0 nparams nf : Nat) (primNindices ordLeanPos : Array Nat) :
    List (Nat × Array KExpr × Sum Nat Nat × Array KExpr) → Array KRecField →
    Except Failure (Array KRecField)
  | List.nil, acc => pure acc
  | (rLeanPos, xs, target, qIdxs) :: rest, acc => do
    let bmap := mkOrdPosBVarMap ordLeanPos nparams rLeanPos nf
    let rfTele ← remapSaturateTele kE p0 nparams primNindices bmap 0 xs.toList #[]
    let rfIdxs ← remapSaturateAt kE p0 nparams primNindices bmap xs.size qIdxs.toList #[]
    thinPrimRecFields kE p0 nparams nf primNindices ordLeanPos rest
      (acc.push { tele := rfTele, target, indices := rfIdxs })

/-- Translate a list of primary constructor result indices into `ordCtx` via `resMap`. -/
def translateResIdxs (st : RawState) (lps : List Name) (resMap : Nat → Option Nat) :
    List Export.Expr → Array KExpr → Except Failure (Array KExpr)
  | List.nil, acc => pure acc
  | idxExpr :: rest, acc => do
    let ki ← translateExportExpr st lps List.nil true (some resMap) 0 idxExpr
    translateResIdxs st lps resMap rest (acc.push ki)

/-- Classify one primary constructor's fields in `stFtemp` (`F_temp`), accumulating ordinary fields,
recursive fields, `earlierRec`, and the stable source-position partition `ordLeanPos ++ recLeanPos`. -/
def checkPrimCtorFieldsInFTemp (st stFtemp : RawState) (kg : KGadgets)
    (lps sortNames : List Name) (p0 numPrim nparams : Nat)
    (primNindices auxNindices : Array Nat) :
    Nat → List (Export.Expr × Export.Expr) →
    VCtx → List Val → List Nat →
    Array Nat → Array KField → VCtx → List Val →
    Array (Nat × Array KExpr × Sum Nat Nat × Array KExpr) →
    Store → Store →
    Except Failure (Array Nat × Array KField × Array (Nat × Array KExpr × Sum Nat Nat × Array KExpr) ×
      List Nat × Store × Store)
  | _, List.nil, _, _, earlierRec, ordLeanPos, ordFields, _, _, rawRecs, fSt, inferSt =>
    pure (ordLeanPos, ordFields, rawRecs, earlierRec, fSt, inferSt)
  | leanPos, (fExprOrig, fExprRepl) :: rest, fieldCtx, fieldVs, earlierRec,
      ordLeanPos, ordFields, ordCtxE, ordVsE, rawRecs, fSt, inferSt => do
    let ℓ := lps.length
    let kFieldFtemp ← translateExportExpr stFtemp lps List.nil false none (nparams + leanPos) fExprRepl
    let some (vFieldFtemp, fSt1) := evalM stFtemp.kE stFtemp.ka ℓ stFtemp.fuel kFieldFtemp
        (VEnv.mk (FLevel.params ℓ) fieldVs) fSt
      | throw (failOrFuelExhausted stFtemp.fuel (.reject .shape) fun f =>
          (evalM stFtemp.kE stFtemp.ka ℓ f kFieldFtemp
            (VEnv.mk (FLevel.params ℓ) fieldVs) Store.empty).isSome)
    let (fClass, fSt2) ← classifyFieldInFTemp stFtemp kg p0 numPrim ℓ nparams leanPos sortNames
      primNindices auxNindices earlierRec fieldCtx fieldVs fExprRepl kFieldFtemp vFieldFtemp fSt1
    let (ordLeanPos', ordFields', ordCtxE', ordVsE', rawRecs', earlierRec', inferSt') ←
      match fClass with
      | .ordinaryFast => do
        let bmap := mkOrdPosBVarMap ordLeanPos nparams leanPos ordFields.size
        let kOrdTy ← translateExportExpr st lps List.nil true (some bmap) 0 fExprOrig
        let (u, st1) ← inferFieldSort st.kE st.ka ℓ st.fuel ordCtxE ordVsE kOrdTy inferSt
        let some (vOrdTy, st2) := evalM st.kE st.ka ℓ st.fuel kOrdTy
            (VEnv.mk (FLevel.params ℓ) ordVsE) st1
          | throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
              (evalM st.kE st.ka ℓ f kOrdTy (VEnv.mk (FLevel.params ℓ) ordVsE) Store.empty).isSome)
        pure (ordLeanPos.push leanPos, ordFields.push { type := kOrdTy, level := u },
          ordCtxE.push vOrdTy, Val.neutral (.var (nparams + ordFields.size)) List.nil :: ordVsE,
          rawRecs, earlierRec, st2)
      | .ordinaryWhnf kClean => do
        let bmap := mkOrdPosBVarMap ordLeanPos nparams leanPos ordFields.size
        let some kOrdRaw := kExprRemapBVars bmap 0 kClean | throw (.reject .positivity)
        let kOrdTy ← saturateAllInds st.kE p0 nparams primNindices kOrdRaw
        let (u, st1) ← inferFieldSort st.kE st.ka ℓ st.fuel ordCtxE ordVsE kOrdTy inferSt
        let some (vOrdTy, st2) := evalM st.kE st.ka ℓ st.fuel kOrdTy
            (VEnv.mk (FLevel.params ℓ) ordVsE) st1
          | throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
              (evalM st.kE st.ka ℓ f kOrdTy (VEnv.mk (FLevel.params ℓ) ordVsE) Store.empty).isSome)
        pure (ordLeanPos.push leanPos, ordFields.push { type := kOrdTy, level := u },
          ordCtxE.push vOrdTy, Val.neutral (.var (nparams + ordFields.size)) List.nil :: ordVsE,
          rawRecs, earlierRec, st2)
      | .recursive xs target qIdxs =>
        pure (ordLeanPos, ordFields, ordCtxE, ordVsE,
          rawRecs.push (leanPos, xs, target, qIdxs), leanPos :: earlierRec, inferSt)
    checkPrimCtorFieldsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams primNindices auxNindices
      (leanPos + 1) rest (fieldCtx.push vFieldFtemp)
      (Val.neutral (.var (nparams + leanPos)) List.nil :: fieldVs)
      earlierRec' ordLeanPos' ordFields' ordCtxE' ordVsE' rawRecs' fSt2 inferSt'

/-- Classify all constructors of one primary sort `ty` (`s`) in `stFtemp`. -/
def checkPrimSortCtorsInFTemp (st stFtemp : RawState) (kg : KGadgets)
    (lps sortNames : List Name) (p0 numPrim nparams : Nat)
    (primNindices auxNindices : Array Nat)
    (pCtxF : VCtx) (pVsF : List Val) (pCtxE : VCtx) (pVsE : List Val)
    (ctors : List Export.Constructor) (ty : Export.InductiveType) (s : Nat)
    (sRepl : Array Export.Expr) :
    Nat → List Name → Array KCtor → Array (Array Nat) → Store → Store →
    Except Failure (Array KCtor × Array (Array Nat) × Store × Store)
  | _, List.nil, sCtors, sOrders, fSt, inferSt => pure (sCtors, sOrders, fSt, inferSt)
  | c, cname :: rest, sCtors, sOrders, fSt, inferSt => do
    let some ctor := ctors.find? (·.name == cname) | throw (.reject .shape)
    let some restRepl := sRepl[c]? | throw .internal
    let (_, ctorRestOrig) ← takeForallsDirect nparams ctor.type
    let (fieldExprsOrig, _) := peelForallsDirect ctorRestOrig
    let (fieldExprsRepl, ctorCodRepl) := peelForallsDirect restRepl
    unless ctor.numFields == fieldExprsRepl.size && fieldExprsOrig.size == fieldExprsRepl.size do
      throw (.reject .shape)
    let (ordLeanPos, ordFields, rawRecs, earlierRec, fSt', inferSt') ←
      checkPrimCtorFieldsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams primNindices auxNindices
        0 (fieldExprsOrig.toList.zip fieldExprsRepl.toList)
        pCtxF pVsF List.nil #[] #[] pCtxE pVsE #[] fSt inferSt
    let (codHd, codArgs) := spineOfExport ctorCodRepl
    let some expectedNi := primNindices[s]? | throw .internal
    unless codHd == .const ty.name (lps.map Export.Level.param) &&
        codArgs.length == nparams + expectedNi &&
        paramArgsMatch nparams fieldExprsRepl.size codArgs do
      throw (.reject .shape)
    let resIdxsExpr := (codArgs.drop nparams).toArray
    unless resIdxsExpr.all (fun ix =>
        !hasOccActive sortNames ix && independentRec fieldExprsRepl.size earlierRec 0 ix) do
      throw (.reject .positivity)
    let nf := ordFields.size
    let recFields ← thinPrimRecFields st.kE p0 nparams nf primNindices ordLeanPos rawRecs.toList #[]
    let resMap := mkOrdPosBVarMap ordLeanPos nparams fieldExprsRepl.size nf
    let resIdxs ← translateResIdxs st lps resMap resIdxsExpr.toList #[]
    let mo := ordLeanPos ++ rawRecs.map (·.1)
    checkPrimSortCtorsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams primNindices auxNindices
      pCtxF pVsF pCtxE pVsE ctors ty s sRepl (c + 1) rest
      (sCtors.push { ordinary := ordFields, recursive := recFields, targetIndices := resIdxs })
      (sOrders.push mo) fSt' inferSt'

/-- Classify all constructors of all primary sorts `types` in `stFtemp`. -/
def checkPrimSortsInFTemp (st stFtemp : RawState) (kg : KGadgets)
    (lps sortNames : List Name) (p0 numPrim nparams : Nat)
    (primNindices auxNindices : Array Nat)
    (pCtxF : VCtx) (pVsF : List Val) (pCtxE : VCtx) (pVsE : List Val)
    (ctors : List Export.Constructor) (primReplaced : Array (Array Export.Expr)) :
    Nat → List Export.InductiveType → Array (Array KCtor) → Array (Array (Array Nat)) →
    Store → Store →
    Except Failure (Array (Array KCtor) × Array (Array (Array Nat)) × Store × Store)
  | _, List.nil, kCtors, metaOrders, fSt, inferSt => pure (kCtors, metaOrders, fSt, inferSt)
  | s, ty :: rest, kCtors, metaOrders, fSt, inferSt => do
    let some sRepl := primReplaced[s]? | throw .internal
    let (sCtors, sOrders, fSt', inferSt') ←
      checkPrimSortCtorsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams primNindices auxNindices
        pCtxF pVsF pCtxE pVsE ctors ty s sRepl 0 ty.ctors #[] #[] fSt inferSt
    checkPrimSortsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams primNindices auxNindices
      pCtxF pVsF pCtxE pVsE ctors primReplaced (s + 1) rest
      (kCtors.push sCtors) (metaOrders.push sOrders) fSt' inferSt'

/-- Classify all fields of one specialized copied auxiliary constructor in `stFtemp`. -/
def checkAuxCtorFieldsInFTemp (st stFtemp : RawState) (kg : KGadgets)
    (lps sortNames : List Name) (p0 numPrim nparams nTot : Nat)
    (primNindices auxNindices toMetaA : Array Nat) :
    Nat → List Export.Expr → VCtx → List Val → List Nat →
    Array Nat → Array (Array KExpr) → Array (Sum Nat Nat) → Array (Array KExpr) → Store →
    Except Failure (Array Nat × Array (Array KExpr) × Array (Sum Nat Nat) × Array (Array KExpr) ×
      List Nat × Store)
  | _, List.nil, _, _, earlierRec, ihFieldPos, ihTele, ihTarget, ihIndices, fSt =>
    pure (ihFieldPos, ihTele, ihTarget, ihIndices, earlierRec, fSt)
  | o, fExprRepl :: rest, fieldCtx, fieldVs, earlierRec,
      ihFieldPos, ihTele, ihTarget, ihIndices, fSt => do
    let ℓ := lps.length
    let kFieldFtemp ← translateExportExpr stFtemp lps List.nil false none (nparams + o) fExprRepl
    let some (vFieldFtemp, fSt1) := evalM stFtemp.kE stFtemp.ka ℓ stFtemp.fuel kFieldFtemp
        (VEnv.mk (FLevel.params ℓ) fieldVs) fSt
      | throw (failOrFuelExhausted stFtemp.fuel (.reject .shape) fun f =>
          (evalM stFtemp.kE stFtemp.ka ℓ f kFieldFtemp
            (VEnv.mk (FLevel.params ℓ) fieldVs) Store.empty).isSome)
    let (fClass, fSt2) ← classifyFieldInFTemp stFtemp kg p0 numPrim ℓ nparams o sortNames
      primNindices auxNindices earlierRec fieldCtx fieldVs fExprRepl kFieldFtemp vFieldFtemp fSt1
    let (ihFieldPos', ihTele', ihTarget', ihIndices', earlierRec') ←
      match fClass with
      | .ordinaryFast | .ordinaryWhnf _ =>
        pure (ihFieldPos, ihTele, ihTarget, ihIndices, earlierRec)
      | .recursive xs target qIdxs => do
        let some m := toMetaA[o]? | throw .internal
        let bmap := mkAuxFieldBVarMap toMetaA nparams o nTot
        let xsMapped ← remapSaturateTele st.kE p0 nparams primNindices bmap 0 xs.toList #[]
        let idxsMapped ← remapSaturateAt st.kE p0 nparams primNindices bmap xs.size qIdxs.toList #[]
        pure (ihFieldPos.push m, ihTele.push xsMapped, ihTarget.push target,
          ihIndices.push idxsMapped, o :: earlierRec)
    checkAuxCtorFieldsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams nTot
      primNindices auxNindices toMetaA (o + 1) rest
      (fieldCtx.push vFieldFtemp) (Val.neutral (.var (nparams + o)) List.nil :: fieldVs)
      earlierRec' ihFieldPos' ihTele' ihTarget' ihIndices' fSt2

/-- Classify all copied constructors of one auxiliary view `a` in `stFtemp`. -/
def checkAuxCtorsInFTemp (st stFtemp : RawState) (kg : KGadgets)
    (lps sortNames : List Name) (p0 numPrim nparams a : Nat)
    (primNindices auxNindices : Array Nat) (pCtxF : VCtx) (pVsF : List Val)
    (spec : AuxKSpec) (sOrdersA : Array (Array Nat)) (aRepl : Array Export.Expr) :
    Nat → List KCtor → Array KAuxCtor → Store →
    Except Failure (Array KAuxCtor × Store)
  | _, List.nil, auxCtors, fSt => pure (auxCtors, fSt)
  | cA, kcA :: rest, auxCtors, fSt => do
    let nfA := kcA.ordinary.size
    let nrA := kcA.recursive.size
    let nTot := nfA + nrA
    let some moA := sOrdersA[cA]? | throw (.reject .shape)
    let some (toMetaA, _) := orderMapsArr? moA nTot | throw .internal
    let some bodyRepl := aRepl[cA]? | throw .internal
    let (auxFieldExprs, auxCod) ← takeForallsDirect nTot bodyRepl
    let (ihFieldPos, ihTele, ihTarget, ihIndices, earlierRec, fSt') ←
      checkAuxCtorFieldsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams nTot
        primNindices auxNindices toMetaA 0 auxFieldExprs.toList pCtxF pVsF List.nil
        #[] #[] #[] #[] fSt
    let (codHd, codArgs) := spineOfExport auxCod
    unless codHd == .const (auxPlaceholderName a) (lps.map Export.Level.param) &&
        codArgs.length == nparams + spec.nindices &&
        paramArgsMatch nparams nTot codArgs do
      throw (.reject .shape)
    unless (codArgs.drop nparams).all (fun ix =>
        !hasOccActive sortNames ix && independentRec nTot earlierRec 0 ix) do
      throw (.reject .positivity)
    checkAuxCtorsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams a
      primNindices auxNindices pCtxF pVsF spec sOrdersA aRepl (cA + 1) rest
      (auxCtors.push {
        ctorNfields := nfA
        ctorNrecFields := nrA
        ihFieldPos
        ihTarget
        ihTele
        ihIndices
      }) fSt'

/-- Classify all copied auxiliary views `0..auxQueue.size-1` in `stFtemp`. -/
def checkAuxSortsInFTemp (st stFtemp : RawState) (kg : KGadgets)
    (lps sortNames : List Name) (p0 numPrim nparams : Nat)
    (primNindices auxNindices : Array Nat) (pCtxF : VCtx) (pVsF : List Val)
    (auxKSpecs : Array AuxKSpec) (auxReplaced : Array (Array Export.Expr)) :
    Nat → List RawAuxKey → Array KAuxSort → Store →
    Except Failure (Array KAuxSort × Store)
  | _, List.nil, auxSorts, fSt => pure (auxSorts, fSt)
  | a, _ :: rest, auxSorts, fSt => do
    let some spec := auxKSpecs[a]? | throw .internal
    let some aRepl := auxReplaced[a]? | throw .internal
    let some (KEntry.inductive kIa) := st.kE[spec.containerPos]? | throw .internal
    let some ctorsA := kIa.ctors[spec.sort]? | throw .internal
    let some sOrdersA := st.ctorOrders.get? (spec.containerPos, spec.sort) | throw (.reject .shape)
    unless aRepl.size == ctorsA.size do throw (.reject .shape)
    let (auxCtors, fSt') ←
      checkAuxCtorsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams a
        primNindices auxNindices pCtxF pVsF spec sOrdersA aRepl 0 ctorsA.toList #[] fSt
    checkAuxSortsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams
      primNindices auxNindices pCtxF pVsF auxKSpecs auxReplaced (a + 1) rest
      (auxSorts.push {
        containerPos := spec.containerPos
        sort := spec.sort
        nindices := spec.nindices
        levels := spec.levels
        params := spec.paramsForKI
        ctors := auxCtors
      }) fSt'

/-- Step 5 positivity & field exchange (`ideas/inductive-admission.md` §5):
classifies every field of every primary and auxiliary constructor using certified full kernel
WHNF in family-only world `stFtemp` (`F_temp`), checks target index rec-independence, and produces
thinned `KCtor`s, `metaOrders`, and `KAuxSort`s. -/
def checkStep5Positivity (st stFtemp : RawState) (first : Export.InductiveType)
    (kParams : Array KExpr) (kIndices : Array (Array KExpr))
    (pVsE : List Val) (pCtxE : VCtx) (inferSt0 : Store)
    (types : List Export.InductiveType) (ctors : List Export.Constructor)
    (disc : DiscoveryResult) (auxKSpecs : Array AuxKSpec) :
    Except Failure (Array (Array KCtor) × Array (Array (Array Nat)) × Array KAuxSort) := do
  let lps := first.levelParams
  let ℓ := lps.length
  let nparams := first.numParams
  let p0 := st.kE.size
  let numPrim := types.length
  let sortNames := types.map (·.name)
  let primNindices := kIndices.map Array.size
  let auxNindices := auxKSpecs.map (·.nindices)
  let kg := KGadgets.detect st.table st.kE
  let (pCtxF, pVsF, fSt0) ←
    evalParamTeleInEnv stFtemp.kE stFtemp.ka ℓ stFtemp.fuel 0 kParams.toList VCtx.empty List.nil Store.empty
  let (kCtors, metaOrders, fSt1, _) ←
    checkPrimSortsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams primNindices auxNindices
      pCtxF pVsF pCtxE pVsE ctors disc.primReplaced 0 types #[] #[] fSt0 inferSt0
  let (auxSorts, _) ←
    checkAuxSortsInFTemp st stFtemp kg lps sortNames p0 numPrim nparams primNindices auxNindices
      pCtxF pVsF auxKSpecs disc.auxReplaced 0 disc.auxQueue.toList #[] fSt1
  pure (kCtors, metaOrders, auxSorts)

/-- Compute `(isRec, isReflexive)` over one constructor's post-parameter written field domains
before positivity WHNF (`ideas/inductive-admission.md` §9). -/
def fieldsFlags (sortNames : List Name) (fields : Array Export.Expr) : Bool × Bool :=
  fields.foldl (fun (isR, isRefl) dom =>
    if mentionsActive sortNames dom then
      let refl := match dom with | .forallE _ _ => true | _ => false
      (true, isRefl || refl)
    else (isR, isRefl)) (false, false)

/-- Pure declarative §9 computation of `(isRec, isReflexive)` over all expanded primary and
copied auxiliary constructors before positivity WHNF (`ideas/inductive-admission.md` §9). -/
def computeIndFlags (sortNames : List Name)
    (primReplaced auxReplaced : Array (Array Export.Expr)) : Bool × Bool :=
  let stepArr (acc : Bool × Bool) (arr : Array (Array Export.Expr)) : Bool × Bool :=
    arr.foldl (fun a ctors =>
      ctors.foldl (fun (isR, isRefl) bodyRepl =>
        let (r, rf) := fieldsFlags sortNames (peelForallsDirect bodyRepl).1
        (isR || r, isRefl || rf)) a) acc
  stepArr (stepArr (false, false) primReplaced) auxReplaced

/-- §8.1 common semantic result level on every auxiliary view (including 0-constructor views):
checks `level_eq(C.level{ls}, blockLevel)` for every `kaux ∈ auxSorts`. -/
def checkStep8AuxLevels (kE : KEnv) (ℓ : Nat) (blockLevel : FLevel) :
    List KAuxSort → Except Failure Unit
  | List.nil => pure ()
  | kaux :: rest => do
    let some (.inductive kIa) := kE[kaux.containerPos]? | throw .internal
    unless checkLevelValid ℓ (kIa.level.inst kaux.levels) &&
        kLevelEq ℓ (kIa.level.inst kaux.levels) blockLevel do
      throw (.reject .shape)
    checkStep8AuxLevels kE ℓ blockLevel rest

/-- §8.2 global field-sort disjunction (`L ≡ 0 ∨ b ≤ L`, NOT the weaker pointwise `imax b L ≤ L`)
checked in genuine family-only world `stFtemp` (`F_temp`) on every field domain of one constructor. -/
def checkFieldSortsInFTemp (stFtemp : RawState) (lps : List Name) (blockLevel : FLevel)
    (nparams : Nat) : Nat → List Export.Expr → VCtx → List Val → Store → Except Failure Store
  | _, List.nil, _, _, s => pure s
  | idx, fExpr :: rest, curCtx, curVs, s => do
    let kField ← translateExportExpr stFtemp lps List.nil false none (nparams + idx) fExpr
    let ρ := VEnv.mk (FLevel.params lps.length) curVs
    let some (vSort, s1) := inferM stFtemp.kE stFtemp.ka lps.length stFtemp.fuel curCtx kField ρ s
      | throw (failOrFuelExhausted stFtemp.fuel (.reject .shape) fun f =>
          (inferM stFtemp.kE stFtemp.ka lps.length f curCtx kField ρ Store.empty).isSome)
    let some (.sort b, s2) := whnfM stFtemp.kE stFtemp.ka lps.length stFtemp.fuel true curCtx vSort s1
      | throw (failOrFuelExhausted stFtemp.fuel (.reject .shape) fun f =>
          match whnfM stFtemp.kE stFtemp.ka lps.length f true curCtx vSort Store.empty with
          | some (.sort _, _) => true | _ => false)
    unless kLevelEq lps.length blockLevel .zero || kLevelLe lps.length b blockLevel do
      throw (.reject .shape)
    let some (vField, s3) := evalM stFtemp.kE stFtemp.ka lps.length stFtemp.fuel kField ρ s2
      | throw (failOrFuelExhausted stFtemp.fuel (.reject .shape) fun f =>
          (evalM stFtemp.kE stFtemp.ka lps.length f kField ρ Store.empty).isSome)
    checkFieldSortsInFTemp stFtemp lps blockLevel nparams (idx + 1) rest
      (curCtx.push vField) (Val.neutral (.var (nparams + idx)) List.nil :: curVs) s3

/-- Check §8.2 global field-sort disjunction across all constructors of one sort. -/
def checkCtorListFieldSortsInFTemp (stFtemp : RawState) (lps : List Name) (blockLevel : FLevel)
    (nparams : Nat) (pCtxF : VCtx) (pVsF : List Val) :
    List Export.Expr → Store → Except Failure Store
  | List.nil, s => pure s
  | bodyRepl :: rest, s => do
    let (fields, _) := peelForallsDirect bodyRepl
    let s' ← checkFieldSortsInFTemp stFtemp lps blockLevel nparams 0 fields.toList pCtxF pVsF s
    checkCtorListFieldSortsInFTemp stFtemp lps blockLevel nparams pCtxF pVsF rest s'

/-- Check §8.2 global field-sort disjunction across all sorts in a list of constructor arrays. -/
def checkSortListFieldSortsInFTemp (stFtemp : RawState) (lps : List Name) (blockLevel : FLevel)
    (nparams : Nat) (pCtxF : VCtx) (pVsF : List Val) :
    List (Array Export.Expr) → Store → Except Failure Store
  | List.nil, s => pure s
  | ctorBodies :: rest, s => do
    let s' ← checkCtorListFieldSortsInFTemp stFtemp lps blockLevel nparams pCtxF pVsF ctorBodies.toList s
    checkSortListFieldSortsInFTemp stFtemp lps blockLevel nparams pCtxF pVsF rest s'

/-- §8.4 elimination universe (`only_prop = !kI.largeElim`) and `isK` checks on supplied recursors. -/
def checkStep8RecElimFlags (kI : KInductive) : List Export.Recursor → Except Failure Unit
  | List.nil => pure ()
  | r :: rest => do
    let expectedNl := if kI.largeElim then kI.nlevels + 1 else kI.nlevels
    unless r.levelParams.length == expectedNl && r.k == kI.isK do
      throw (.reject .shape)
    checkStep8RecElimFlags kI rest

/-- Step 8 universe, stored-body, and elimination verification (`ideas/inductive-admission.md` §8):
1. Common semantic result level `L` across all primary formers (checked in Step 2) and all
   auxiliary views (including 0-constructor views).
2. Global field-sort disjunction `L ≡ 0 ∨ b ≤ L` in genuine family-only world `F_temp` across
   every field of every primary and copied auxiliary constructor.
3. Expanded-block `only_prop` / `isK` agreement with every supplied recursor. -/
def checkStep8Universes (st stFtemp : RawState) (first : Export.InductiveType)
    (kI : KInductive) (disc : DiscoveryResult) (recs : List Export.Recursor) :
    Except Failure Unit := do
  let lps := first.levelParams
  let ℓ := lps.length
  unless checkLevelValid ℓ kI.level do
    throw (.reject .shape)
  checkStep8AuxLevels st.kE ℓ kI.level kI.auxSorts.toList
  let some ((pVsF, pCtxF), s0) :=
    checkKTeleTypesM stFtemp.kE stFtemp.ka ℓ st.fuel none List.nil VCtx.empty kI.params Store.empty
    | throw (.reject .shape)
  let s1 ← checkSortListFieldSortsInFTemp stFtemp lps kI.level kI.params.size pCtxF pVsF
    disc.primReplaced.toList s0
  let _ ← checkSortListFieldSortsInFTemp stFtemp lps kI.level kI.params.size pCtxF pVsF
    disc.auxReplaced.toList s1
  checkStep8RecElimFlags kI recs

/-- Assemble `KInductive` and recursor name bindings after Steps 2–7 and verify `isRec`/`isReflexive`. -/
def assembleKInductive (first : Export.InductiveType) (kParams : Array KExpr)
    (kIndices : Array (Array KExpr)) (blockLevel : FLevel)
    (kCtors : Array (Array KCtor)) (auxSorts : Array KAuxSort)
    (computedIsRec computedIsReflexive : Bool)
    (types : List Export.InductiveType) (recs : List Export.Recursor) :
    Except Failure (KInductive × List (Name × Sum Nat Nat)) := do
  unless first.isRec == computedIsRec && first.isReflexive == computedIsReflexive do
    throw (.reject .shape)
  let sortNames := types.map (·.name)
  let kI : KInductive := {
    nlevels := first.levelParams.length
    params := kParams
    indices := kIndices
    level := blockLevel
    ctors := kCtors
    auxSorts := auxSorts
  }
  let expectedRecs : List (Name × Sum Nat Nat) :=
    (sortNames.zipIdx.map fun (nm, s) => (Name.str nm "rec", Sum.inl s)) ++
    ((List.range auxSorts.size).map fun a => (Name.str first.name s!"rec_{a + 1}", Sum.inr a))
  let boundRecs ← recs.mapM fun r =>
    match expectedRecs.find? (·.1 == r.name) with
    | some pair => pure pair
    | none => throw (.reject .shape)
  pure (kI, boundRecs)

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
    (boundRecs : List (Name × Sum Nat Nat))
    (omittedRecs : List Name := List.nil) :
    Std.HashMap Name KBinding ×
    Std.HashMap (Nat × Nat) (Array (Array Nat)) ×
    Std.HashMap (Nat × Nat) (Array Name) :=
  let t1 := insertIndTypeCtorTable table pos types metaOrders
  let (co1, cn1) := types.zipIdx.foldl (fun (co, cn) (ty, s) =>
    (co.insert (pos, s) (metaOrders[s]?.getD #[]),
     cn.insert (pos, s) ty.ctors.toArray)) (ctorOrders, ctorNames)
  let t2 := boundRecs.foldl (fun t (rn, sNat) => t.insert rn (.recr pos sNat metaOrders)) t1
  let t3 := omittedRecs.foldl (fun t rn => t.insert rn .reserved) t2
  (t3, co1, cn1)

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
      match ctors.find? (·.name == cn) with
      | some ctor =>
        unless ctor.numFields == kc.ordinary.size + kc.recursive.size do throw (.reject .shape)
      | none => throw (.reject .shape)
    | _ => throw (.reject .shape)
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
inhabited by `.head (.ind pos s (FLevel.params nlevels))` in `st'`. -/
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
      throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
        checkKTypeEq f st.kE st.ka kI.nlevels kty expectedTy)
    unless checkKTermType st'.fuel st'.kE st'.ka kI.nlevels
        (.head (.ind pos s (FLevel.params kI.nlevels))) kty do
      throw (failOrFuelExhausted st'.fuel (.reject .shape) fun f =>
        checkKTermType f st'.kE st'.ka kI.nlevels (.head (.ind pos s (FLevel.params kI.nlevels))) kty)
    checkIndTypesPost st st' pos kI (s + 1) rest

/-- Certify that every submitted constructor `ctor.type` in `ctors` translates in `stTypes`
(predecessor + block inductive types only — no block constructors, recursors, or own projections!)
to a closed type inhabited by the bound constructor term `ctor.name.{levelParams}` in `st'`. -/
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
    unless checkKTermType st'.fuel st'.kE st'.ka nlevels kcTerm kcty do
      throw (failOrFuelExhausted st'.fuel (.reject .shape) fun f =>
        checkKTermType f st'.kE st'.ka nlevels kcTerm kcty)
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
      throw (failOrFuelExhausted st'.fuel (.reject .shape) fun f =>
        (checkKTermEqStore f st'.kE st'.ka expectedNl krhs expectedRhs Store.empty).1)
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
      unless checkKTermType st'.fuel st'.kE st'.ka expectedNl krTerm krty do
        throw (failOrFuelExhausted st'.fuel (.reject .shape) fun f =>
          checkKTermType f st'.kE st'.ka expectedNl krTerm krty)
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

/-! ### Staged worlds `F` (family-only) and `C` (families + constructors, no recursors/ι/K/η) -/

/-- Check that every original constructor `ctor.type` translates and inhabits a sort in the
genuine family-only world `stFPrimary` (`E_F`: `E₀` extended by only the `m` primary formers
as opaque axioms — no constructors, recursors, projections, K, or structure-η). -/
def checkCtorsInF (stFPrimary : RawState) (ℓ : Nat) :
    List Export.Constructor → Except Failure Unit
  | List.nil => pure ()
  | ctor :: rest => do
    let kctyF ← translateExportExpr stFPrimary ctor.levelParams List.nil false none 0 ctor.type
    unless checkKClosedType stFPrimary.fuel stFPrimary.kE stFPrimary.ka ℓ kctyF do
      throw (failOrFuelExhausted stFPrimary.fuel (.reject .shape) fun f =>
        checkKClosedType f stFPrimary.kE stFPrimary.ka ℓ kctyF)
    checkCtorsInF stFPrimary ℓ rest

/-- Push one sort's original constructors as opaque `.axiom` entries extending `kECur`, building
the genuine constructor-only world `C` (`E_C`). -/
def pushSortCtorsInC (stFPrimary : RawState) (ctors : List Export.Constructor) (ℓ s : Nat) :
    Nat → List Name → KEnv → Std.HashMap Name KBinding → Std.HashMap (Nat × Nat) Nat →
    Except Failure (KEnv × Std.HashMap Name KBinding × Std.HashMap (Nat × Nat) Nat)
  | _, List.nil, kECur, tabC, flatMap => pure (kECur, tabC, flatMap)
  | c, cn :: rest, kECur, tabC, flatMap => do
    let some ctor := ctors.find? (·.name == cn) | throw (.reject .shape)
    let kctyF ← translateExportExpr stFPrimary ctor.levelParams List.nil false none 0 ctor.type
    let cPos := kECur.size
    let some kENext := checkDecl stFPrimary.fuel kECur (KDecl.axiom ℓ kctyF) stFPrimary.ka
      | throw (failOrFuelExhausted stFPrimary.fuel (.reject .shape) fun f =>
          (checkDecl f kECur (KDecl.axiom ℓ kctyF) stFPrimary.ka).isSome)
    pushSortCtorsInC stFPrimary ctors ℓ s (c + 1) rest kENext
      (tabC.insert cn (.const cPos ℓ)) (flatMap.insert (s, c) cPos)

/-- Push all primary constructors of all sorts in `types` as opaque `.axiom` entries extending `E_F`,
constructing world `C` (`E_C`: `E₀` + opaque primary formers + opaque primary constructors,
with zero new recursors, ι, K, projections, structure-η/unit-η, or literal privileges). -/
def pushAllCtorsInC (stFPrimary : RawState) (ctors : List Export.Constructor) (ℓ : Nat) :
    Nat → List Export.InductiveType → KEnv → Std.HashMap Name KBinding → Std.HashMap (Nat × Nat) Nat →
    Except Failure (KEnv × Std.HashMap Name KBinding × Std.HashMap (Nat × Nat) Nat)
  | _, List.nil, kECur, tabC, flatMap => pure (kECur, tabC, flatMap)
  | s, ty :: rest, kECur, tabC, flatMap => do
    let (kE1, tab1, fm1) ← pushSortCtorsInC stFPrimary ctors ℓ s 0 ty.ctors kECur tabC flatMap
    pushAllCtorsInC stFPrimary ctors ℓ (s + 1) rest kE1 tab1 fm1

/-- Un-permute constructor fields `fds' ++ recFds'` back to Lean source order using `toMeta`,
throwing `.internal` if any index is out of bounds. -/
def unpermuteCtorArgs (toMeta : Array Nat) (fds' recFds' : Array KExpr)
    (o k : Nat) (acc : Array KExpr) : Except Failure (Array KExpr) :=
  if _h : o < k then do
    let some m := toMeta[o]? | throw .internal
    let arg ←
      if m < fds'.size then
        match fds'[m]? with | some a => pure a | none => throw .internal
      else
        match recFds'[m - fds'.size]? with | some a => pure a | none => throw .internal
    unpermuteCtorArgs toMeta fds' recFds' (o + 1) k (acc.push arg)
  else pure acc
termination_by k - o

mutual
/-- Total rewrite of primary family and constructor heads at `pos` inside a generated recursor type
into the corresponding opaque axiom constants of world `C` (`stC`), un-permuting constructor fields
back to Lean source order. Throws `.internal` on any missing constructor slot or permutation row. -/
def indHeadsToAxiomsInC (pos numPrim : Nat)
    (ctorFlatPos : Std.HashMap (Nat × Nat) Nat)
    (metaOrders : Array (Array (Array Nat))) (e : KExpr) : Except Failure KExpr :=
  match e with
  | .ind p s fls ps is => do
    have := array_sizeOf_toList_lt ps
    have := array_sizeOf_toList_lt is
    let ps' := (← indHeadsToAxiomsInCList pos numPrim ctorFlatPos metaOrders ps.toList).toArray
    let is' := (← indHeadsToAxiomsInCList pos numPrim ctorFlatPos metaOrders is.toList).toArray
    if p == pos then
      if s < numPrim then pure (kApps (.const (pos + s) fls) (ps' ++ is'))
      else throw .internal
    else pure (.ind p s fls ps' is')
  | .ctor p s c fls ps fds recFds => do
    have := array_sizeOf_toList_lt ps
    have := array_sizeOf_toList_lt fds
    have := array_sizeOf_toList_lt recFds
    let ps' := (← indHeadsToAxiomsInCList pos numPrim ctorFlatPos metaOrders ps.toList).toArray
    let fds' := (← indHeadsToAxiomsInCList pos numPrim ctorFlatPos metaOrders fds.toList).toArray
    let recFds' := (← indHeadsToAxiomsInCList pos numPrim ctorFlatPos metaOrders recFds.toList).toArray
    if p == pos then
      let some flatPos := ctorFlatPos.get? (s, c) | throw .internal
      let k := fds'.size + recFds'.size
      let some mo := metaOrders[s]?.bind (·[c]?) | throw .internal
      let some (toMeta, _) := orderMapsArr? mo k | throw .internal
      let leanArgs ← unpermuteCtorArgs toMeta fds' recFds' 0 k #[]
      pure (kApps (.const flatPos fls) (ps' ++ leanArgs))
    else pure (.ctor p s c fls ps' fds' recFds')
  | .head (.ind p s fls) =>
    if p == pos then
      if s < numPrim then pure (.const (pos + s) fls) else throw .internal
    else pure (.head (.ind p s fls))
  | .head (.ctor p s c fls) =>
    if p == pos then
      match ctorFlatPos.get? (s, c) with
      | some flatPos => pure (.const flatPos fls)
      | none => throw .internal
    else pure (.head (.ctor p s c fls))
  | .recr p s ls l ps ms mins is maj => do
    have := array_sizeOf_toList_lt ps
    have := array_sizeOf_toList_lt ms
    have := array_sizeOf_toList_lt mins
    have := array_sizeOf_toList_lt is
    let ps' := (← indHeadsToAxiomsInCList pos numPrim ctorFlatPos metaOrders ps.toList).toArray
    let ms' := (← indHeadsToAxiomsInCList pos numPrim ctorFlatPos metaOrders ms.toList).toArray
    let mins' := (← indHeadsToAxiomsInCList pos numPrim ctorFlatPos metaOrders mins.toList).toArray
    let is' := (← indHeadsToAxiomsInCList pos numPrim ctorFlatPos metaOrders is.toList).toArray
    let maj' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders maj
    pure (.recr p s ls l ps' ms' mins' is' maj')
  | .quot p l α r => do
    let α' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders α
    let r' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders r
    pure (.quot p l α' r')
  | .quotMk p l α r a => do
    let α' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders α
    let r' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders r
    let a' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders a
    pure (.quotMk p l α' r' a')
  | .quotLift p l1 l2 α r β f h a => do
    let α' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders α
    let r' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders r
    let β' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders β
    let f' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders f
    let h' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders h
    let a' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders a
    pure (.quotLift p l1 l2 α' r' β' f' h' a')
  | .quotInd p l α r β f a => do
    let α' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders α
    let r' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders r
    let β' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders β
    let f' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders f
    let a' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders a
    pure (.quotInd p l α' r' β' f' a')
  | .proj pu p s fi e => do
    let e' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders e
    pure (.proj pu p s fi e')
  | .app f a => do
    let f' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders f
    let a' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders a
    pure (.app f' a')
  | .lam t b => do
    let t' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders t
    let b' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders b
    pure (.lam t' b')
  | .forallE t b => do
    let t' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders t
    let b' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders b
    pure (.forallE t' b')
  | .letE t v b => do
    let t' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders t
    let v' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders v
    let b' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders b
    pure (.letE t' v' b')
  | e => pure e
termination_by sizeOf e

def indHeadsToAxiomsInCList (pos numPrim : Nat)
    (ctorFlatPos : Std.HashMap (Nat × Nat) Nat)
    (metaOrders : Array (Array (Array Nat))) (es : List KExpr) : Except Failure (List KExpr) :=
  match es with
  | List.nil => pure List.nil
  | x :: xs => do
    let x' ← indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders x
    let xs' ← indHeadsToAxiomsInCList pos numPrim ctorFlatPos metaOrders xs
    pure (x' :: xs')
termination_by sizeOf es
end

/-- Build the expected Lean-order recursor type for `(pos, sNat)` translated into world `C` (`stC`). -/
def buildExpectedRecTyInC (kE' : KEnv)
    (ctorOrders : Std.HashMap (Nat × Nat) (Array (Array Nat)))
    (pos numPrim : Nat) (ctorFlatPos : Std.HashMap (Nat × Nat) Nat)
    (kI : KInductive) (expectedNl : Nat) (sNat : Sum Nat Nat)
    (fls : Array FLevel) (fl : FLevel) (metaOrders : Array (Array (Array Nat))) :
    Except Failure KExpr := do
  let (outerTys, _) ← buildPermRecrOuterTys kE' ctorOrders kI expectedNl pos sNat fls fl metaOrders
  let some (lsEnv, canonPiTy) := headTypeKExpr kE' (.recr pos sNat fls fl) | throw .internal
  let nidx ← match sNat with
    | .inl s₀ => match kI.indices[s₀]? with | some idx => pure idx.size | none => throw .internal
    | .inr a => match kI.auxSorts[a]? with | some ka => pure ka.nindices | none => throw .internal
  let arity := kI.params.size + kI.motiveCount + kI.minorCount + nidx + 1
  let (_, canonRet) ← peelPiK arity (canonPiTy.instSubst lsEnv #[] 0)
  indHeadsToAxiomsInC pos numPrim ctorFlatPos metaOrders (kPiTele outerTys canonRet)

/-- Check that every supplied recursor `recDecl.type` translates and is type-equal to the
expected recursor type in the genuine constructor-only world `stC` (`E_C`), where no new
recursors, ι, K, projections, structure-η/unit-η, or literal privileges exist. -/
def checkRecsInC (stC : RawState) (kE' : KEnv)
    (ctorOrders : Std.HashMap (Nat × Nat) (Array (Array Nat)))
    (pos numPrim : Nat) (ctorFlatPos : Std.HashMap (Nat × Nat) Nat)
    (kI : KInductive) (metaOrders : Array (Array (Array Nat))) :
    List (Export.Recursor × Sum Nat Nat) → Except Failure Unit
  | List.nil => pure ()
  | (recDecl, sNat) :: rest => do
    let expectedNl := if kI.largeElim then kI.nlevels + 1 else kI.nlevels
    let (fl, fls) : FLevel × Array FLevel :=
      if kI.largeElim then
        (.param 0, Array.ofFn fun i : Fin kI.nlevels => FLevel.param (i.val + 1))
      else
        (.zero, FLevel.params kI.nlevels)
    let krtyC ← translateExportExpr stC recDecl.levelParams List.nil false none 0 recDecl.type
    let expRecTyC ← buildExpectedRecTyInC kE' ctorOrders pos numPrim ctorFlatPos kI
      expectedNl sNat fls fl metaOrders
    unless checkKTypeEq stC.fuel stC.kE stC.ka expectedNl krtyC expRecTyC do
      throw (failOrFuelExhausted stC.fuel (.reject .shape) fun f =>
        checkKTypeEq f stC.kE stC.ka expectedNl krtyC expRecTyC)
    checkRecsInC stC kE' ctorOrders pos numPrim ctorFlatPos kI metaOrders rest

/-! ### Stepping a single raw `Export.Decl` -/

def stepRawDecl (st : RawState) (d : Export.Decl) : Except Failure RawState := do
  if st.fuel == 0 then throw (.decline .unreducedOccurrence)
  match d with
  | .«axiom» c isUnsafe =>
    if isUnsafe then throw (.decline .unsafe)
    checkNonQuotDeclName c.name
    checkLevelParamsUnique c.levelParams
    checkFreshNames st.table ([c.name])
    let kty ← translateExportExpr st c.levelParams List.nil false none 0 c.type
    let some kE' := checkDecl st.fuel st.kE (KDecl.axiom c.levelParams.length kty) st.ka
      | throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
          (checkDecl f st.kE (KDecl.axiom c.levelParams.length kty) st.ka).isSome)
    let pos := st.kE.size
    pure { st with kE := kE', table := st.table.insert c.name (.const pos c.levelParams.length) }
  | .«def» c value safety hints =>
    if safety != .safe then throw (.decline .unsafe)
    checkNonQuotDeclName c.name
    checkLevelParamsUnique c.levelParams
    checkFreshNames st.table ([c.name])
    let kty ← translateExportExpr st c.levelParams List.nil false none 0 c.type
    let kval ← translateExportExpr st c.levelParams List.nil false none 0 value
    let some kE' := checkDecl st.fuel st.kE
        (KDecl.def c.levelParams.length kty kval (some (hintsToHeight hints))) st.ka
      | throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
          (checkDecl f st.kE
            (KDecl.def c.levelParams.length kty kval (some (hintsToHeight hints))) st.ka).isSome)
    let pos := st.kE.size
    let st' := {
      st with
      kE := kE'
      table := st.table.insert c.name (.const pos c.levelParams.length)
    }
    pure (updateDefAccelMeta st' c.name pos)
  | .«theorem» c value =>
    checkNonQuotDeclName c.name
    checkLevelParamsUnique c.levelParams
    checkFreshNames st.table ([c.name])
    let kty ← translateExportExpr st c.levelParams List.nil false none 0 c.type
    let kval ← translateExportExpr st c.levelParams List.nil false none 0 value
    let some kE' := checkDecl st.fuel st.kE (KDecl.theorem c.levelParams.length kty kval) st.ka
      | throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
          (checkDecl f st.kE (KDecl.theorem c.levelParams.length kty kval) st.ka).isSome)
    let pos := st.kE.size
    pure { st with kE := kE', table := st.table.insert c.name (.const pos c.levelParams.length) }
  | .«opaque» c value isUnsafe =>
    if isUnsafe then throw (.decline .unsafe)
    checkNonQuotDeclName c.name
    checkLevelParamsUnique c.levelParams
    checkFreshNames st.table ([c.name])
    let kty ← translateExportExpr st c.levelParams List.nil false none 0 c.type
    let kval ← translateExportExpr st c.levelParams List.nil false none 0 value
    let some kE' := checkDecl st.fuel st.kE (KDecl.opaque c.levelParams.length kty kval) st.ka
      | throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
          (checkDecl f st.kE (KDecl.opaque c.levelParams.length kty kval) st.ka).isSome)
    let pos := st.kE.size
    pure { st with kE := kE', table := st.table.insert c.name (.const pos c.levelParams.length) }
  | .quot c kind =>
    unless c.name == expectedQuotName kind do throw (.reject .shape)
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
    let kParams ← extractFirstParams st sortNames first
    checkStep2CtorParams st sortNames first.levelParams first.numParams kParams ctors
    checkStep3Uniformity sortNames first.levelParams first.numParams ctors
    checkStep4CtorShapes sortNames first.levelParams first.numParams types ctors
    let disc ← runNestedDiscovery st first.levelParams sortNames first.numParams types ctors
    checkStep7NestedGuards disc.groups disc.auxReplaced
    let (kIndices, blockLevel, pVsE, pCtxE, inferSt0) ← peelAllFormersInE st first kParams types
    let (stFPrimary, stFtemp, auxKSpecs) ←
      buildFTempEnv st first kParams kIndices blockLevel types disc.auxQueue
    checkCtorsInF stFPrimary first.levelParams.length ctors
    let (kEC, tabC, ctorFlatPos) ←
      pushAllCtorsInC stFPrimary ctors first.levelParams.length 0 types
        stFPrimary.kE stFPrimary.table ∅
    let stC : RawState := { stFPrimary with kE := kEC, table := tabC }
    let (kCtors, metaOrders, auxSorts) ←
      checkStep5Positivity st stFtemp first kParams kIndices pVsE pCtxE inferSt0
        types ctors disc auxKSpecs
    unless auxSorts.size == disc.auxQueue.size do
      throw (.reject .shape)
    let (computedIsRec, computedIsReflexive) :=
      computeIndFlags sortNames disc.primReplaced disc.auxReplaced
    let (kI, boundRecs) ←
      assembleKInductive first kParams kIndices blockLevel kCtors auxSorts
        computedIsRec computedIsReflexive types recs
    checkStep1IndPost st.table first kI types recs boundRecs
    checkStep8Universes st stFtemp first kI disc recs
    -- §8.3: homogeneous nested blocks whose common result level may vanish are admissible in the
    -- spec, but currently uncertified by the Stage 5 positional `1 ≤ L` guard; report `.decline .nested`
    -- (distinct from `.reject`) until Stage 6 lands.
    if kI.auxSorts.size > 0 && !kLevelLe kI.nlevels (.succ .zero) kI.level then
      throw (.decline .nested)
    let pos := st.kE.size
    let some kE' := checkDecl st.fuel st.kE (KDecl.inductive kI) st.ka
      | throw (failOrFuelExhausted st.fuel (.reject .shape) fun f =>
          (checkDecl f st.kE (KDecl.inductive kI) st.ka).isSome)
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
    let suppliedRecNames := recs.map (·.name)
    let omittedRecs := (genRecNames types kI.auxSorts.size).filter fun rn => !suppliedRecNames.contains rn
    let (table, ctorOrders, ctorNames) :=
      insertIndBindings st.table st.ctorOrders st.ctorNames pos types metaOrders boundRecs omittedRecs
    let indSources := st.indSources.insert pos (buildStoredIndSource first kI.auxSorts.size types ctors)
    let stMid := { st with kE := kE', table, ctorOrders, ctorNames, indSources }
    checkIndShapePost stMid pos kI first kParams types ctors recs boundRecs
    checkIndTypesPost st stMid pos kI 0 types
    checkIndCtorsPost stTypes stMid pos kI.nlevels ctors
    checkRecsInC stC kE' st.ctorOrders pos types.length ctorFlatPos kI metaOrders
      (recs.zip (boundRecs.map Prod.snd))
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
