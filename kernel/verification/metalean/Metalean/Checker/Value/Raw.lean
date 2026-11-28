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
- `Export.Driver` runner (`checkRawStream`) for `metalean value <input>`.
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

/-- Auxiliary package positions tracked for `String` literal and `Nat.sub` verification. -/
structure StrPosTrack where
  natPos? : Option Nat := none
  listPos? : Option Nat := none
  charPos? : Option Nat := none
  charOfNatPos? : Option Nat := none
  stringOfListPos? : Option Nat := none
  stringPos? : Option Nat := none
  natPredPos? : Option Nat := none
  deriving Inhabited

def StrPosTrack.toKStrAccel? (t : StrPosTrack) : Option KStrAccel := do
  let natPos ← t.natPos?
  let listPos ← t.listPos?
  let charPos ← t.charPos?
  let charOfNatPos ← t.charOfNatPos?
  let stringOfListPos ← t.stringOfListPos?
  let stringPos ← t.stringPos?
  pure ⟨⟨natPos, listPos, charPos, charOfNatPos, stringOfListPos⟩,
    .ind stringPos 0 #[] #[] #[]⟩

/-- Mutable-style state of the executable value-kernel raw stream checker. -/
structure RawState where
  kE : KEnv
  ka : KAccel
  table : Std.HashMap Name KBinding
  defs : Export.Definitions
  strTrack : StrPosTrack
  /-- Map from `(indPos, sort)` to each constructor's `metaOrder` (for `.proj` and `.recr`). -/
  ctorOrders : Std.HashMap (Nat × Nat) (Array (Array Nat))
  fuel : Nat
  deriving Inhabited

def RawState.initial (fuel : Nat := 10000) : RawState where
  kE := #[.inductive kPUnitBlock]
  ka := { punitPos? := some 0 }
  table := ∅
  defs := ∅
  strTrack := {}
  ctorOrders := ∅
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

/-- Build a closed λ-wrapper for recursor `(pos, sNat)` when any primary constructor has
a non-identity `metaOrder` (permuting each non-identity minor's field arguments). -/
def buildPermRecrWrapper (kE : KEnv) (kI : KInductive) (ℓ pos : Nat) (sNat : Sum Nat Nat)
    (fls : Array FLevel) (fl : FLevel) (metaOrders : Array (Array (Array Nat))) :
    Except Failure KExpr := do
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
  let rec peelPi : Nat → KExpr → Except Failure (Array KExpr × KExpr)
    | 0, e => pure (#[], e)
    | n + 1, .forallE d b => do
      let (ds, r) ← peelPi n b
      pure (#[d] ++ ds, r)
    | _, _ => throw .internal
  let (canonTys, _) ← peelPi arity (canonPiTy.instSubst lsEnv #[] 0)
  -- For each primary minor at index `mi = kI.primaryMinorOffset s₀ + c`:
  -- permute its field binders in the outer binder type AND wrap the minor argument inside the body.
  let mut outerTys := canonTys
  let mut minorArgs : Array KExpr := Array.ofFn fun i : Fin nmin =>
    KExpr.bvar (1 + nidx + (nmin - 1 - i.val))
  for s₀ in [:kI.nsorts] do
    let some cs := kI.ctors[s₀]? | throw .internal
    for c in [:cs.size] do
      let some kc := cs[c]? | throw .internal
      let mo := (metaOrders[s₀]?.bind (·[c]?)).getD (Array.ofFn fun i : Fin (kc.ordinary.size + kc.recursive.size) => i.val)
      let nf := kc.ordinary.size
      let nr := kc.recursive.size
      let k := nf + nr
      if !isIdentityOrderArr mo k then
        let some (toMeta, toLean) := orderMapsArr? mo k | throw .internal
        let mi := kI.primaryMinorOffset s₀ + c
        let binderPos := np + nm + mi
        let some canonMinorTy := canonTys[binderPos]? | throw .internal
        -- `canonMinorTy` has `nf + nr + nr` binders: ord, rec, ih
        let (mTys, mRet) ← peelPi (k + nr) canonMinorTy
        -- Permute the first `k` binders from canonical order to Lean order for the outer binder type:
        -- At outer binder position `o` (`0 ≤ o < k`), canonical field `j` lives at leanPos `toLean[j]`
        -- In `mTys[m]`, bvars `< m` refer to canonical fields `0..m-1` (depth `m`), bvars `≥ m` refer to outer context.
        let outerMinorFieldTys ← (Array.ofFn fun o : Fin k => o).mapM fun o => do
          let some m := toMeta[o.val]? | throw .internal
          let some mt := mTys[m]? | throw .internal
          -- Substitute canonical bvars `0..m-1` (which are `j = m - 1 - bvar`) with lean bvar `o - 1 - toLean[j]`
          let sub ← (Array.ofFn fun j : Fin m => j).mapM fun j => do
            let some lp := toLean[j.val]? | throw .internal
            pure (if lp < o.val then KExpr.bvar (o.val - 1 - lp) else KExpr.bvar 0)
          -- Note: `mt` has `m` local binders above outer scope `binderPos`. We lift outer bvars by `o - m`?
          -- Use `instSubst`? `mt` has `m` inner bvars + `binderPos` outer bvars = `binderPos + m` total!
          -- Build full substitution of length `binderPos + m`: outer bvars shifted by `o` + `sub`!
          let outerSub := kBlockVars o.val binderPos
          pure (mt.instSubst (FLevel.params ℓ) (outerSub ++ sub) 0)
        -- For IH binders (`r = 0..nr-1`) and `mRet`: substitute canonical fields `0..k-1` with lean bvars!
        let fieldSubAt (extra : Nat) : Except Failure (Array KExpr) :=
          (Array.ofFn fun j : Fin k => j).mapM fun j => do
            let some lp := toLean[j.val]? | throw .internal
            pure (KExpr.bvar (extra + (k - 1 - lp)))
        let outerIhTys ← (Array.ofFn fun r : Fin nr => r).mapM fun r => do
          let some it := mTys[k + r.val]? | throw .internal
          let fsub ← fieldSubAt r.val
          let outerSub := kBlockVars (k + r.val) binderPos
          let ihSub := kBlockVars 0 r.val
          pure (it.instSubst (FLevel.params ℓ) (outerSub ++ fsub ++ ihSub) 0)
        let fsubRet ← fieldSubAt nr
        let outerSubRet := kBlockVars (k + nr) binderPos
        let ihSubRet := kBlockVars 0 nr
        let outerRet := mRet.instSubst (FLevel.params ℓ) (outerSubRet ++ fsubRet ++ ihSubRet) 0
        outerTys := outerTys.set! binderPos (kPiTele outerMinorFieldTys (kPiTele outerIhTys outerRet))
        -- Now build wrapped minor argument in body at depth `arity`:
        -- `fun (ord_0 .. ord_{nf-1}) (rec_0 .. rec_{nr-1}) (ih_0 .. ih_{nr-1}) =>
        --    minor_var leanField_0 .. leanField_{k-1} ih_0 .. ih_{nr-1}`
        let shiftToBody := arity - binderPos
        let bodyMTys := mTys.mapIdx fun j ty => ty.lift j shiftToBody
        let minorVar := KExpr.bvar (k + nr + 1 + nidx + (nmin - 1 - mi))
        let leanFieldArgs ← (Array.ofFn fun o : Fin k => o).mapM fun o => do
          let some m := toMeta[o.val]? | throw .internal
          pure (KExpr.bvar (nr + (k - 1 - m)))
        let ihArgs := kBlockVars 0 nr
        let wrappedMinor := kLamTele bodyMTys (kApps (kApps minorVar leanFieldArgs) ihArgs)
        minorArgs := minorArgs.set! mi wrappedMinor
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
        if us.length == kI.nlevels + 1 then
          match us with
          | u :: rest => pure (← translateExportLevel lps u, ← translateExportLevels lps rest)
          | [] => throw (.reject .arity)
        else if us.length == kI.nlevels then
          pure (.zero, ← translateExportLevels lps us)
        else throw (.reject .arity)
      let allId := (List.range kI.nsorts).all fun s₀ =>
        match kI.ctors[s₀]? with
        | some cs => (List.range cs.size).all fun c =>
          match cs[c]? with
          | some kc =>
            let k := kc.ordinary.size + kc.recursive.size
            let mo := (metaOrders[s₀]?.bind (·[c]?)).getD (Array.ofFn fun i : Fin k => i.val)
            isIdentityOrderArr mo k
          | none => true
        | none => true
      if allId then
        pure (applyList (.head (.recr pos sNat fls fl)) args)
      else
        let wrap ← buildPermRecrWrapper st.kE kI lps.length pos sNat fls fl metaOrders
        pure (applyList wrap args)
    | some (.quot pos kind) =>
      let fls ← translateExportLevels lps us
      let expected := match kind with | .lift => 2 | _ => 1
      unless fls.size == expected do throw (.reject .arity)
      pure (applyList (.head (.quot pos kind fls)) args)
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
      let mo := (st.ctorOrders.get? (pos, sort)).bind (·[0]?)
        |>.getD (Array.ofFn fun i : Fin (nf + nr) => i.val)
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

def takeForallsWhnf (defs : Export.Definitions) :
    Nat → Export.Expr → Except Failure (Array Export.Expr × Export.Expr)
  | 0, e => pure (#[], Export.whnf defs e)
  | k + 1, e => do
    let .forallE t b := Export.whnf defs e | throw (.reject .arity)
    let (rest, cod) ← takeForallsWhnf defs k b
    pure (#[t] ++ rest, cod)

partial def peelForallsWhnf (defs : Export.Definitions) (e : Export.Expr) :
    Array Export.Expr × Export.Expr :=
  match Export.whnf defs e with
  | .forallE t b =>
    let (rest, cod) := peelForallsWhnf defs b
    (#[t] ++ rest, cod)
  | e' => (#[], e')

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

def paramArgsMatch (nparams offset : Nat) (args : List Export.Expr) : Bool :=
  (List.range nparams).all fun p => args[p]? == some (.bvar (nparams + offset - 1 - p))

def levelArgsMatch (lps : List Name) (us : List Export.Level) : Bool :=
  us == lps.map Export.Level.param

/-- Key for deduplicating discovered auxiliary container views in BFS order. -/
structure AuxKey where
  containerPos : Nat
  sort : Nat
  levels : Array FLevel
  params : Array KExpr
  deriving BEq

def findOrEnqueueAux (queue : Array AuxKey) (key : AuxKey) : Nat × Array AuxKey :=
  match queue.findIdx? (· == key) with
  | some idx => (idx, queue)
  | none => (queue.size, queue.push key)

/-- Peel a `KExpr` spine `(head, args)` after `kExprHeadWhnf`. -/
def kSpineOf : KExpr → KExpr × Array KExpr
  | .app f a =>
    let (h, as) := kSpineOf f
    (h, as.push a)
  | e => (e, #[])

/-- Peel Π-binders from a `KExpr` using `kExprHeadWhnf`. -/
partial def peelKForalls (kE : KEnv) (ℓ depth fuel : Nat) (e : KExpr) :
    Array KExpr × KExpr :=
  match kExprHeadWhnf kE ℓ depth fuel e with
  | .forallE t b =>
    let (rest, cod) := peelKForalls kE ℓ (depth + 1) fuel b
    (#[t] ++ rest, cod)
  | w => (#[], w)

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

/-- Analyze a raw `Export.Decl.inductive` block (ordinary, mutual, interleaved, or nested)
into a `KInductive` + per-constructor `metaOrders` + recursor-name mapping. -/
def analyzeRawInductive (st : RawState)
    (types : List Export.InductiveType) (ctors : List Export.Constructor)
    (recNames : List Name) :
    Except Failure (KInductive × Array (Array (Array Nat)) × List (Name × Sum Nat Nat)) := do
  let first :: _ := types | throw (.reject .shape)
  if types.any (·.isUnsafe) then throw (.decline .unsafe)
  let lps := first.levelParams
  checkLevelParamsUnique lps
  if types.any (·.levelParams != lps) then throw (.reject .shape)
  if ctors.any (·.levelParams != lps) then throw (.reject .shape)
  let nparams := first.numParams
  if types.any (·.numParams != nparams) then throw (.reject .arity)
  let allCtorNames := types.flatMap (·.ctors)
  if ctors.length != allCtorNames.length then throw (.reject .shape)
  if allCtorNames.any fun cn => (ctors.find? (·.name == cn)).isNone then
    throw (.reject .shape)
  let sortNames := types.map (·.name)
  let selfPos := st.kE.size
  let selfSorts : List (Name × Nat × Nat) :=
    sortNames.zipIdx.map fun (nm, s) => (nm, selfPos, s)
  -- Peel params and indices for each primary sort
  let (paramExprs, _) ← takeForallsWhnf st.defs nparams first.type
  let mut kParams : Array KExpr := #[]
  for p in [:nparams] do
    let some pe := paramExprs[p]? | throw .internal
    let kp ← translateExportExpr st lps List.nil true none p pe
    kParams := kParams.push kp
  let mut kIndices : Array (Array KExpr) := #[]
  let mut nindicesArr : Array Nat := #[]
  let mut blockLevel? : Option FLevel := none
  for ty in types do
    let (_, rest) ← takeForallsWhnf st.defs nparams ty.type
    let (idxExprs, cod) ← takeForallsWhnf st.defs ty.numIndices rest
    let .sort lvlExpr := cod | throw (.reject .shape)
    let fl ← translateExportLevel lps lvlExpr
    match blockLevel? with
    | none => blockLevel? := some fl
    | some fl0 =>
      unless kLevelEq lps.length fl fl0 do throw (.reject .shape)
    let mut kIdxs : Array KExpr := #[]
    for j in [:idxExprs.size] do
      let some ie := idxExprs[j]? | throw .internal
      let ki ← translateExportExpr st lps List.nil true none (nparams + j) ie
      kIdxs := kIdxs.push ki
    kIndices := kIndices.push kIdxs
    nindicesArr := nindicesArr.push idxExprs.size
  let some blockLevel := blockLevel? | throw .internal
  -- Classify constructor fields and discover initial nested auxiliary views!
  let mut auxQueue : Array AuxKey := #[]
  let mut rawShapes : Array (Array RawCtorShape) := #[]
  for (ty, s) in types.zipIdx do
    let mut sShapes : Array RawCtorShape := #[]
    for cname in ty.ctors do
      let some ctor := ctors.find? (·.name == cname) | throw (.reject .shape)
      let (_, ctorRest) ← takeForallsWhnf st.defs nparams ctor.type
      let (fieldExprs, ctorCod) := peelForallsDirect ctorRest
      let mut ords : Array RawOrdField := #[]
      let mut recs : Array RawRecField := #[]
      for leanPos in [:fieldExprs.size] do
        let some fExpr := fieldExprs[leanPos]? | throw .internal
        let (binders, fCod) := peelForallsWhnf st.defs fExpr
        if binders.any (mentionsAnyName sortNames) then throw (.reject .positivity)
        if !mentionsAnyName sortNames fCod then
          ords := ords.push { leanPos, type := fExpr }
        else
          let (hd, args) := spineOfExport fCod
          match hd with
          | .const nm us =>
            match sortNames.idxOf? nm with
            | some targetSort =>
              if !levelArgsMatch lps us then throw (.reject .positivity)
              if !paramArgsMatch nparams (leanPos + binders.size) args then
                throw (.reject .positivity)
              let recIdxs := (args.drop nparams).toArray
              if recIdxs.any (mentionsAnyName sortNames) then throw (.reject .positivity)
              recs := recs.push { leanPos, binders, target := .inl targetSort, indices := recIdxs }
            | none =>
              -- Nested container occurrence!
              match st.table.get? nm with
              | some (.ind cPos cSort) =>
                let some (KEntry.inductive kIa) := st.kE[cPos]? | throw .internal
                let cFls ← translateExportLevels lps us
                unless cFls.size == kIa.nlevels do throw (.reject .arity)
                let cNp := kIa.params.size
                let some cIdxTele := kIa.indices[cSort]? | throw .internal
                unless args.length == cNp + cIdxTele.size do throw (.reject .arity)
                let cParamExprs := args.take cNp
                let cIdxExprs := (args.drop cNp).toArray
                if cIdxExprs.any (mentionsAnyName sortNames) then throw (.reject .positivity)
                -- Container params must depend only on block's `nparams` params (not fields/binders)!
                let shift := leanPos + binders.size
                let paramOnlyMap : Nat → Option Nat := fun k =>
                  if k < shift then none
                  else if k - shift < nparams then some (k - shift)
                  else none
                let mut cKParams : Array KExpr := #[]
                for cpe in cParamExprs do
                  let kp0 ← translateExportExpr st lps selfSorts true (some paramOnlyMap) 0 cpe
                  let kp := normalizeSelfInds selfPos nparams nindicesArr kp0
                  cKParams := cKParams.push kp
                let (auxIdx, q') := findOrEnqueueAux auxQueue
                  { containerPos := cPos, sort := cSort, levels := cFls, params := cKParams }
                auxQueue := q'
                recs := recs.push { leanPos, binders, target := .inr auxIdx, indices := cIdxExprs }
              | _ => throw (.decline .unreducedOccurrence)
          | _ => throw (.decline .unreducedOccurrence)
      -- Check constructor return type
      let (codHd, codArgs) := spineOfExport ctorCod
      match codHd with
      | .const nm us =>
        if sortNames.idxOf? nm != some s then throw (.reject .shape)
        if !levelArgsMatch lps us then throw (.reject .shape)
        if !paramArgsMatch nparams fieldExprs.size codArgs then throw (.reject .shape)
        let expectedNi := nindicesArr[s]?.getD 0
        if codArgs.length != nparams + expectedNi then throw (.reject .arity)
        sShapes := sShapes.push { ords, recs, resultIndices := (codArgs.drop nparams).toArray }
      | _ => throw (.reject .shape)
    rawShapes := rawShapes.push sShapes
  -- BFS process `auxQueue` to build `KAuxSort`s (handles nested-of-nested like `Array`/`List`!)
  let mut auxSorts : Array KAuxSort := #[]
  let mut auxCursor := 0
  let mut bfsFuel := 256
  while auxCursor < auxQueue.size do
    if bfsFuel == 0 then throw (.reject .positivity)
    bfsFuel := bfsFuel - 1
    let some key := auxQueue[auxCursor]? | throw .internal
    auxCursor := auxCursor + 1
    let some (KEntry.inductive kIa) := st.kE[key.containerPos]? | throw .internal
    let some idxTeleA := kIa.indices[key.sort]? | throw .internal
    let some ctorsA := kIa.ctors[key.sort]? | throw .internal
    let mut auxCtors : Array KAuxCtor := #[]
    for kcA in ctorsA do
      let nfA := kcA.ordinary.size
      let nrA := kcA.recursive.size
      let mut ihFieldPos : Array Nat := #[]
      let mut ihTele : Array (Array KExpr) := #[]
      let mut ihTarget : Array (Sum Nat Nat) := #[]
      let mut ihIndices : Array (Array KExpr) := #[]
      -- 1. Inspect ordinary fields of container constructor `kcA`
      for f in [:nfA] do
        let some fd := kcA.ordinary[f]? | throw .internal
        -- Specialize `fd.type` at `key.levels` and `key.params` lifted by `f` (for `f` prior fields)
        let psSub := key.params.map (·.lift 0 f)
        let fdsSub := kBlockVars 0 f
        let specTy := fd.type.instSubst key.levels (psSub ++ fdsSub) 0
        let (fTele, ihCod) := peelKForalls st.kE lps.length (nparams + f) st.fuel specTy
        if !kExprNoOcc selfPos ihCod then
          -- Must be a positive occurrence: either primary `selfPos` or another container!
          if fTele.any (fun t => !kExprNoOcc selfPos t) then
            throw (.reject .positivity)
          match asIndHeadApp st.kE ihCod with
          | some (p', s', fls', ps', is') =>
            if p' == selfPos then
              -- Primary sort target `.inl s'`!
              if fls' != FLevel.params lps.length then throw (.reject .positivity)
              if ps' != kBlockVars (f + fTele.size) nparams then throw (.reject .positivity)
              if is'.any (fun t => !kExprNoOcc selfPos t) then throw (.reject .positivity)
              ihFieldPos := ihFieldPos.push f
              ihTele := ihTele.push fTele
              ihTarget := ihTarget.push (.inl s')
              ihIndices := ihIndices.push is'
            else
              -- Nested-of-nested container! Lower `ps'` from depth `nparams + f + fTele.size` to `nparams`!
              let some loweredPs := kExprArrLower (f + fTele.size) 0 ps'
                | throw (.reject .positivity)
              if is'.any (fun t => !kExprNoOcc selfPos t) then throw (.reject .positivity)
              let (a', q') := findOrEnqueueAux auxQueue
                { containerPos := p', sort := s', levels := fls', params := loweredPs }
              auxQueue := q'
              ihFieldPos := ihFieldPos.push f
              ihTele := ihTele.push fTele
              ihTarget := ihTarget.push (.inr a')
              ihIndices := ihIndices.push is'
          | none => throw (.reject .positivity)
      -- 2. Inspect recursive fields of container constructor `kcA`
      for r in [:nrA] do
        let some krfA := kcA.recursive[r]? | throw .internal
        let psSub := key.params.map (·.lift 0 nfA)
        let fdsSub := kBlockVars 0 nfA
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
        let (a', q') := findOrEnqueueAux auxQueue targetKey
        auxQueue := q'
        ihFieldPos := ihFieldPos.push (nfA + r)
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
  -- Build parameter values once so we can infer ordinary-field sort levels cleanly!
  let mut pVs : List Val := []
  let mut pCtx : VCtx := VCtx.empty
  let mut inferSt : Store := Store.empty
  for p in [:nparams] do
    let some pty := kParams[p]? | throw .internal
    let some (vpty, st1) := evalM st.kE st.ka lps.length st.fuel pty (VEnv.mk (FLevel.params lps.length) pVs) inferSt
      | throw (.reject .shape)
    inferSt := st1
    pCtx := pCtx.push vpty
    pVs := Val.neutral (.var p) List.nil :: pVs
  -- Build primary `KCtor`s and `metaOrders`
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
  -- Bind only recursors present in `recNames`, and verify every name in `recNames` is valid!
  let mut boundRecs : List (Name × Sum Nat Nat) := []
  for rn in recNames do
    match expectedRecs.find? (·.1 == rn) with
    | some pair => boundRecs := boundRecs ++ [pair]
    | none => throw (.reject .shape)
  pure (kI, metaOrders, boundRecs)

/-! ### Verified literal and arithmetic acceleration tracking (`Nat`, `Bool`, `String`) -/

/-- Attempt to activate verified `String` literal acceleration once all 6 package components
are tracked in `st.strTrack` and pass `verifyStrAccel`. -/
def tryActivateStrAccel (st : RawState) : RawState :=
  match st.ka.strPos? with
  | some _ => st
  | none =>
    match st.strTrack.toKStrAccel? with
    | none => st
    | some sa =>
      if verifyStrAccel st.fuel st.kE st.ka
          sa.pos.natPos sa.pos.listPos sa.pos.charPos
          sa.pos.charOfNatPos sa.pos.stringOfListPos
          (st.strTrack.stringPos?.getD 0) then
        match st.strTrack.stringPos? with
        | some strPos =>
          let sa' : KStrAccel := ⟨sa.pos, .ind strPos 0 #[] #[] #[]⟩
          { st with ka := { st.ka with strPos? := some sa' } }
        | none => st
      else st

/-- Verified acceleration update after admitting an inductive block at `pos`.
Only updates `natPos?` / `boolPos?` when currently unset and shape-verified; never overwrites
an already-bound `natPos?` or `boolPos?`. -/
def updateIndAccelMeta (st : RawState) (name : Name) (pos : Nat) : RawState :=
  let st1 :=
    if name == ``Nat then
      match st.ka.natPos?, st.kE[pos]? with
      | none, some (.inductive kI) =>
        if isNatShape kI then
          { st with
            ka := { st.ka with natPos? := some pos }
            strTrack := { st.strTrack with natPos? := some pos } }
        else st
      | _, _ => st
    else if name == ``Bool then
      match st.ka.boolPos?, st.kE[pos]? with
      | none, some (.inductive kI) =>
        if isBoolShape kI then
          { st with ka := { st.ka with boolPos? := some pos } }
        else st
      | _, _ => st
    else if name == ``List then
      match st.kE[pos]? with
      | some (.inductive kI) =>
        if isListBlock kI then
          { st with strTrack := { st.strTrack with listPos? := some pos } }
        else st
      | _ => st
    else if name == ``Char then
      match st.kE[pos]? with
      | some (.inductive kI) =>
        if isCharShape kI then
          { st with strTrack := { st.strTrack with charPos? := some pos } }
        else st
      | _ => st
    else if name == ``String then
      { st with strTrack := { st.strTrack with stringPos? := some pos } }
    else st
  tryActivateStrAccel st1

def updateIndAccelMetaList (st : RawState) (pos : Nat) : List Export.InductiveType → RawState
  | List.nil => st
  | ty :: rest => updateIndAccelMetaList (updateIndAccelMeta st ty.name pos) pos rest

/-- Verified acceleration update after admitting a safe definition at `pos`.
Every accelerated `Nat` operation is only activated if its defining equations pass
`AccelVerify.verifyNat*` in `(st.kE, st.ka)`; otherwise the slot stays `none` and the kernel
falls back to unfolding the actual definition. -/
def updateDefAccelMeta (st : RawState) (name : Name) (pos : Nat) : RawState :=
  let st1 :=
    if name == ``Char.ofNat then
      { st with strTrack := { st.strTrack with charOfNatPos? := some pos } }
    else if name == ``String.ofList then
      { st with strTrack := { st.strTrack with stringOfListPos? := some pos } }
    else if name == ``Nat.pred then
      { st with strTrack := { st.strTrack with natPredPos? := some pos } }
    else if name == ``Nat.add then
      match st.ka.natPos? with
      | some p =>
        if verifyNatAdd st.fuel st.kE st.ka p pos then
          { st with ka := { st.ka with addPos? := some pos } }
        else st
      | none => st
    else if name == ``Nat.sub then
      match st.ka.natPos?, st.strTrack.natPredPos? with
      | some p, some predPos =>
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

/-! ### Post-admission type certification for `.inductive` and `.quot` -/

/-- Certify that every submitted inductive type `ty.type` in `types` translates in `st'` to a
closed type equal to the admitted inductive head `.head (.ind pos s (FLevel.params nlevels))`. -/
def checkIndTypesPost (st' : RawState) (pos nlevels : Nat) :
    Nat → List Export.InductiveType → Except Failure Unit
  | _, List.nil => pure ()
  | s, ty :: rest => do
    if ty.isUnsafe then throw (.decline .unsafe)
    unless ty.levelParams.length == nlevels do throw (.reject .shape)
    let kty ← translateExportExpr st' ty.levelParams List.nil false none 0 ty.type
    unless checkKTermType st'.fuel st'.kE st'.ka nlevels
        (.head (.ind pos s (FLevel.params nlevels))) kty do
      throw (.reject .shape)
    checkIndTypesPost st' pos nlevels (s + 1) rest

/-- Certify that every submitted constructor `ctor.type` in `ctors` translates in `st'` to a
closed type inhabited by the bound constructor term `ctor.name.{levelParams}`. -/
def checkIndCtorsPost (st' : RawState) (pos nlevels : Nat) :
    List Export.Constructor → Except Failure Unit
  | List.nil => pure ()
  | ctor :: rest => do
    unless ctor.levelParams.length == nlevels do throw (.reject .shape)
    match st'.table.get? ctor.name with
    | some (.ctor pos' _ _ _) =>
      unless pos' == pos do throw (.reject .shape)
    | _ => throw (.reject .shape)
    let kcty ← translateExportExpr st' ctor.levelParams List.nil false none 0 ctor.type
    let kcTerm ← translateExportExpr st' ctor.levelParams List.nil false none 0
      (.const ctor.name (ctor.levelParams.map .param))
    unless checkKTermType st'.fuel st'.kE st'.ka nlevels kcTerm kcty do
      throw (.reject .shape)
    checkIndCtorsPost st' pos nlevels rest

def exportQuotKindToK : Export.QuotKind → KQuotKind
  | .type => .type
  | .ctor => .mk
  | .lift => .lift
  | .ind => .ind

def collectIndNames (types : List Export.InductiveType)
    (boundRecs : List (Name × Sum Nat Nat)) : List Name :=
  let fromTypes := types.foldl (fun acc ty => ty.ctors.foldl (fun a cn => cn :: a) (ty.name :: acc)) List.nil
  boundRecs.foldl (fun acc (rn, _) => rn :: acc) fromTypes

def insertIndBindings (table : Std.HashMap Name KBinding)
    (ctorOrders : Std.HashMap (Nat × Nat) (Array (Array Nat)))
    (pos : Nat) (types : List Export.InductiveType)
    (metaOrders : Array (Array (Array Nat)))
    (boundRecs : List (Name × Sum Nat Nat)) :
    Std.HashMap Name KBinding × Std.HashMap (Nat × Nat) (Array (Array Nat)) :=
  let (t1, co1) := types.zipIdx.foldl (fun (t, co) (ty, s) =>
    let t := t.insert ty.name (.ind pos s)
    let sOrders := metaOrders[s]?.getD #[]
    let co := co.insert (pos, s) sOrders
    let t := ty.ctors.zipIdx.foldl (fun t' (cn, c) =>
      t'.insert cn (.ctor pos s c (sOrders[c]?.getD #[]))) t
    (t, co)) (table, ctorOrders)
  let t2 := boundRecs.foldl (fun t (rn, sNat) => t.insert rn (.recr pos sNat metaOrders)) t1
  (t2, co1)

/-! ### Stepping a single raw `Export.Decl` -/

def stepRawDecl (st : RawState) (d : Export.Decl) : Except Failure RawState := do
  match d with
  | .«axiom» c isUnsafe =>
    if isUnsafe then throw (.decline .unsafe)
    checkLevelParamsUnique c.levelParams
    checkFreshNames st.table ([c.name])
    let kty ← translateExportExpr st c.levelParams List.nil false none 0 c.type
    let some kE' := checkDecl st.fuel st.kE (KDecl.axiom c.levelParams.length kty) st.ka
      | throw (.reject .shape)
    let pos := st.kE.size
    pure { st with kE := kE', table := st.table.insert c.name (.const pos c.levelParams.length) }
  | .«def» c value safety _hints =>
    if safety != .safe then throw (.decline .unsafe)
    checkLevelParamsUnique c.levelParams
    checkFreshNames st.table ([c.name])
    let kty ← translateExportExpr st c.levelParams List.nil false none 0 c.type
    let kval ← translateExportExpr st c.levelParams List.nil false none 0 value
    let some kE' := checkDecl st.fuel st.kE (KDecl.def c.levelParams.length kty kval) st.ka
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
    checkLevelParamsUnique c.levelParams
    checkFreshNames st.table ([c.name])
    let kty ← translateExportExpr st c.levelParams List.nil false none 0 c.type
    let kval ← translateExportExpr st c.levelParams List.nil false none 0 value
    let some kE' := checkDecl st.fuel st.kE (KDecl.opaque c.levelParams.length kty kval) st.ka
      | throw (.reject .shape)
    let pos := st.kE.size
    pure { st with kE := kE', table := st.table.insert c.name (.const pos c.levelParams.length) }
  | .quot c kind =>
    checkLevelParamsUnique c.levelParams
    let expectedNl := match kind with | .lift => 2 | _ => 1
    unless c.levelParams.length == expectedNl do throw (.reject .arity)
    checkFreshNames st.table ([c.name])
    let qkind := exportQuotKindToK kind
    let (pos, st') ← match kind with
      | .type => do
        let some (.ind eqPos 0) := st.table.get? `Eq | throw (.reject .eqShape)
        let some kE' := checkDecl st.fuel st.kE (KDecl.quot eqPos) st.ka
          | throw (.reject .eqShape)
        let pos := st.kE.size
        pure (pos, { st with kE := kE', table := st.table.insert c.name (.quot pos .type) })
      | .ctor | .lift | .ind => do
        let some (.quot pos .type) := st.table.get? `Quot | throw (.reject .shape)
        pure (pos, { st with table := st.table.insert c.name (.quot pos qkind) })
    let kty ← translateExportExpr st' c.levelParams List.nil false none 0 c.type
    unless checkKTermType st'.fuel st'.kE st'.ka expectedNl
        (.head (.quot pos qkind (FLevel.params expectedNl))) kty do
      throw (.reject .shape)
    pure st'
  | .«inductive» types ctors recNames =>
    let (kI, metaOrders, boundRecs) ← analyzeRawInductive st types ctors recNames
    let pos := st.kE.size
    checkFreshNames st.table (collectIndNames types boundRecs)
    let some kE' := checkDecl st.fuel st.kE (KDecl.inductive kI) st.ka
      | throw (.reject .shape)
    let (table, ctorOrders) := insertIndBindings st.table st.ctorOrders pos types metaOrders boundRecs
    let st' := { st with kE := kE', table, ctorOrders }
    checkIndTypesPost st' pos kI.nlevels 0 types
    checkIndCtorsPost st' pos kI.nlevels ctors
    pure (updateIndAccelMetaList st' pos types)

/-- Pure list-based raw declaration stream checker (the verified specification of `checkRawStream`). -/
def checkRawDeclsFrom (st : RawState) : List Export.Decl → Except Failure RawState
  | List.nil => pure st
  | d :: ds => do
    let st' ← stepRawDecl st d
    checkRawDeclsFrom st' ds

def checkRawDecls (fuel : Nat) (ds : List Export.Decl) : Except Failure RawState :=
  checkRawDeclsFrom (RawState.initial fuel) ds

/-! ### Streaming driver entry point -/

def checkRawStream (fuel : Nat) (ds : Declarations) : DriverM Unit := do
  let mut st := RawState.initial fuel
  for d in ds do
    let start ← IO.monoNanosNow
    st ← d.check (.ofExcept (stepRawDecl st d.decl))
    ds.log d start

end Metalean.Checker.Value
