/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Helpers
public import Metalean.Checker.Value.Store
public import Metalean.Checker.Value.Accel

@[expose] public section

namespace Metalean.Checker.Value

open Metalean.Checker.Fast (FLevel)

/-- Extract transparent definition data if `v` is a neutral `.const` pointing to a `.def`. -/
def getDefInfo (kE : KEnv) : Val → Option (Nat × Array FLevel × KExpr × Nat × List Val)
  | .neutral (.const pos fls) sp =>
    match kE[pos]? with
    | some (.def _ _ val height) => some (pos, fls, val, height, sp)
    | _ => none
  | _ => none

/-- Look up the declared type of a constant entry at `pos`. -/
def getConstType (kE : KEnv) (pos : Nat) : Option (Nat × KExpr) :=
  match kE[pos]? with
  | some (.axiom nlevels ty) => some (nlevels, ty)
  | some (.theorem nlevels ty) => some (nlevels, ty)
  | some (.opaque nlevels ty) => some (nlevels, ty)
  | some (.def nlevels ty _ _) => some (nlevels, ty)
  | _ => none

/-! ### Accelerated literal & binary-op helpers -/

/-- Extract a concrete `Nat` from a value representing a `Nat` literal or nested `Nat.succ`/`Nat.zero`. -/
def valToNat? (natPos : Nat) : Val → Option Nat
  | .neutral (.natLit np n) [] => if np == natPos then some n else none
  | .neutral (.ctor pos 0 0 fls ps fds recFds) [] =>
    if pos == natPos && fls.isEmpty && ps.isEmpty && fds.isEmpty && recFds.isEmpty then some 0 else none
  | .neutral (.ctor pos 0 1 fls ps fds recFds) [] =>
    if pos == natPos && fls.isEmpty && ps.isEmpty && fds.isEmpty then
      if h : recFds.size = 1 then
        (valToNat? natPos (recFds[0]'(by omega))).map (· + 1)
      else none
    else none
  | _ => none
termination_by v => sizeOf v
decreasing_by
  simp_wf
  have := Array.sizeOf_lt_of_mem (Array.getElem_mem (show 0 < recFds.size by omega))
  omega

/-- Expand a `Nat` literal by one constructor layer (`Nat.zero` or `Nat.succ (n - 1)`). -/
def natLitExpand1 (natPos : Nat) : Nat → Val
  | 0 => .neutral (.ctor natPos 0 0 #[] #[] #[] #[]) []
  | n + 1 => .neutral (.ctor natPos 0 1 #[] #[] #[] #[.neutral (.natLit natPos n) []]) []

/-- Split the outermost two arguments (applied first) off a reversed neutral spine. -/
def splitFirstTwoArgs (sp : List Val) : Option (Val × Val × List Val) :=
  match sp.reverse with
  | va :: vb :: restRev => some (va, vb, restRev.reverse)
  | _ => none

/-- Materialize the result of `KAccel.evalBinOp` as a runtime `Val`. -/
def evalAccelBinOpVal : Sum (Nat × Nat) (Nat × Bool) → Val
  | .inl (natPos, r) => .neutral (.natLit natPos r) []
  | .inr (boolPos, r) => .neutral (.ctor boolPos 0 (if r then 1 else 0) #[] #[] #[] #[]) []

/-- Build the reversed list of fresh generic parameter variables for `I.params{fls}`. -/
def buildGenericParamsM (evalFn : KExpr → VEnv → StoreM Val)
    (fls : Array FLevel) (params : Array KExpr) : StoreM (List Val) :=
  go 0 []
where
  go (i : Nat) (acc : List Val) : StoreM (List Val) :=
    if h : i < params.size then do
      let vty ← evalFn params[i] (VEnv.mk fls acc)
      go (i + 1) ((.neutral (.var i vty) []) :: acc)
    else pure acc
termination_by params.size - i

/-! ### Cache-eligibility predicates (avoid hashing O(1) atoms) -/

/-- Only memoise `evalM` on compound expressions (skipping O(1) atoms). -/
def shouldCacheEval : KExpr → Bool
  | .bvar _ | .sort _ | .const _ _ | .natLit _ _ | .strLit _ _ | .lam _ _ | .forallE _ _ => false
  | _ => true

/-- Only memoise `whnfM` on potentially reducible neutrals. -/
def shouldCacheWhnf (ka : KAccel) (unfoldDelta : Bool) : Val → Bool
  | .neutral (.const pos _) _ => unfoldDelta || ka.isBinOp pos
  | .neutral (.strLit _ _) _ => unfoldDelta
  | .neutral (.proj ..) _ => true
  | .neutral (.structProj ..) _ => true
  | .neutral (.quotLift ..) _ => true
  | .neutral (.quotInd ..) _ => true
  | .neutral (.recr ..) _ => true
  | _ => false

/-- Only memoise `inferValM` on non-trivial values. -/
def shouldCacheInferVal : Val → Bool
  | .sort _ => false
  | .neutral (.var _ _) [] => false
  | .neutral (.natLit _ _) [] => false
  | .neutral (.strLit _ _) [] => false
  | _ => true

/-- Only memoise `inferOnlyM` / `inferM` on compound expressions. -/
def shouldCacheInfer : KExpr → Bool
  | .bvar _ | .sort _ | .natLit _ _ | .strLit _ _ => false
  | _ => true

/-! ### Stateful conversion helpers (`convProofIrrelM`, `convHeadEqM`, `convWildcardM`) -/

/-- Proof-irrelevance check threading `Store` (retains all valid cache entries on failure). -/
def convProofIrrelM (ℓ : Nat) (inferValFn : Val → StoreM Val) (whnfFn : Val → StoreM Val)
    (convFn : Val → Val → Store → Bool × Store) (w₁ w₂ : Val) (st : Store) : Bool × Store :=
  match inferValFn w₁ st with
  | some (t₁, st₁) =>
    match inferValFn t₁ st₁ with
    | some (s₁, st₂) =>
      match whnfFn s₁ st₂ with
      | some (.sort u₁, st₃) =>
        if kLevelEq ℓ u₁ .zero then
          match inferValFn w₂ st₃ with
          | some (t₂, st₄) => convFn t₁ t₂ st₄
          | none => (false, st₃)
        else (false, st₃)
      | some (_, st₃) => (false, st₃)
      | none => (false, st₂)
    | none => (false, st₁)
  | none => (false, st)

/-- Rigid neutral head comparison threading `Store` (without spines). -/
def convHeadOnlyM (ℓ : Nat) (convFn : Val → Val → Store → Bool × Store)
    (h₁ h₂ : VHead) (st : Store) : Bool × Store :=
  match h₁, h₂ with
  | .var l₁ _, .var l₂ _ => (l₁ == l₂, st)
  | .const p₁ ls₁, .const p₂ ls₂ =>
    (p₁ == p₂ && kLevelsEq ℓ ls₁ ls₂, st)
  | .ind p₁ s₁ ls₁ ps₁ is₁, .ind p₂ s₂ ls₂ ps₂ is₂ =>
    if p₁ == p₂ && s₁ == s₂ && kLevelsEq ℓ ls₁ ls₂ then
      let (b1, st1) := all2ArrStore convFn ps₁ ps₂ st
      if b1 then all2ArrStore convFn is₁ is₂ st1 else (false, st1)
    else (false, st)
  | .ctor p₁ s₁ c₁ ls₁ ps₁ fds₁ rec₁, .ctor p₂ s₂ c₂ ls₂ ps₂ fds₂ rec₂ =>
    if p₁ == p₂ && s₁ == s₂ && c₁ == c₂ && kLevelsEq ℓ ls₁ ls₂ then
      let (b1, st1) := all2ArrStore convFn ps₁ ps₂ st
      if b1 then
        let (b2, st2) := all2ArrStore convFn fds₁ fds₂ st1
        if b2 then all2ArrStore convFn rec₁ rec₂ st2 else (false, st2)
      else (false, st1)
    else (false, st)
  | .recr p₁ s₁ ls₁ l₁ ps₁ ms₁ mins₁ is₁ m₁,
    .recr p₂ s₂ ls₂ l₂ ps₂ ms₂ mins₂ is₂ m₂ =>
    if p₁ == p₂ && s₁ == s₂ && kLevelsEq ℓ ls₁ ls₂ && kLevelEq ℓ l₁ l₂ then
      let (b1, st1) := all2ArrStore convFn ps₁ ps₂ st
      if b1 then
        let (b2, st2) := all2ArrStore convFn ms₁ ms₂ st1
        if b2 then
          let (b3, st3) := all2ArrStore convFn mins₁ mins₂ st2
          if b3 then
            let (b4, st4) := all2ArrStore convFn is₁ is₂ st3
            if b4 then convFn m₁ m₂ st4 else (false, st4)
          else (false, st3)
        else (false, st2)
      else (false, st1)
    else (false, st)
  | .structProj p₁ s₁ f₁ ls₁ ps₁ m₁, .structProj p₂ s₂ f₂ ls₂ ps₂ m₂ =>
    if p₁ == p₂ && s₁ == s₂ && f₁ == f₂ && kLevelsEq ℓ ls₁ ls₂ then
      let (b1, st1) := all2ArrStore convFn ps₁ ps₂ st
      if b1 then convFn m₁ m₂ st1 else (false, st1)
    else (false, st)
  | .natLit np₁ n₁, .natLit np₂ n₂ => (np₁ == np₂ && n₁ == n₂, st)
  | .strLit sp₁ s₁, .strLit sp₂ s₂ => (sp₁ == sp₂ && s₁ == s₂, st)
  | .proj pu₁ p₁ s₁ fi₁ m₁, .proj pu₂ p₂ s₂ fi₂ m₂ =>
    if pu₁ == pu₂ && p₁ == p₂ && s₁ == s₂ && fi₁ == fi₂ then
      convFn m₁ m₂ st
    else (false, st)
  | .proj _ p₁ s₁ (.inl f₁) m₁, .structProj p₂ s₂ f₂ _ _ m₂ =>
    if p₁ == p₂ && s₁ == s₂ && f₁ == f₂ then
      convFn m₁ m₂ st
    else (false, st)
  | .structProj p₁ s₁ f₁ _ _ m₁, .proj _ p₂ s₂ (.inl f₂) m₂ =>
    if p₁ == p₂ && s₁ == s₂ && f₁ == f₂ then
      convFn m₁ m₂ st
    else (false, st)
  | .quot p₁ l₁ α₁ r₁, .quot p₂ l₂ α₂ r₂ =>
    if p₁ == p₂ && kLevelEq ℓ l₁ l₂ then
      let (b1, st1) := convFn α₁ α₂ st
      if b1 then convFn r₁ r₂ st1 else (false, st1)
    else (false, st)
  | .quotMk p₁ l₁ α₁ r₁ a₁, .quotMk p₂ l₂ α₂ r₂ a₂ =>
    if p₁ == p₂ && kLevelEq ℓ l₁ l₂ then
      let (b1, st1) := convFn α₁ α₂ st
      if b1 then
        let (b2, st2) := convFn r₁ r₂ st1
        if b2 then convFn a₁ a₂ st2 else (false, st2)
      else (false, st1)
    else (false, st)
  | .quotLift p₁ l₁₁ l₁₂ α₁ r₁ β₁ f₁ h₁ a₁,
    .quotLift p₂ l₂₁ l₂₂ α₂ r₂ β₂ f₂ h₂ a₂ =>
    if p₁ == p₂ && kLevelEq ℓ l₁₁ l₂₁ && kLevelEq ℓ l₁₂ l₂₂ then
      let (b1, st1) := convFn α₁ α₂ st
      if b1 then
        let (b2, st2) := convFn r₁ r₂ st1
        if b2 then
          let (b3, st3) := convFn β₁ β₂ st2
          if b3 then
            let (b4, st4) := convFn f₁ f₂ st3
            if b4 then
              let (b5, st5) := convFn h₁ h₂ st4
              if b5 then convFn a₁ a₂ st5 else (false, st5)
            else (false, st4)
          else (false, st3)
        else (false, st2)
      else (false, st1)
    else (false, st)
  | .quotInd p₁ l₁ α₁ r₁ β₁ f₁ a₁, .quotInd p₂ l₂ α₂ r₂ β₂ f₂ a₂ =>
    if p₁ == p₂ && kLevelEq ℓ l₁ l₂ then
      let (b1, st1) := convFn α₁ α₂ st
      if b1 then
        let (b2, st2) := convFn r₁ r₂ st1
        if b2 then
          let (b3, st3) := convFn β₁ β₂ st2
          if b3 then
            let (b4, st4) := convFn f₁ f₂ st3
            if b4 then convFn a₁ a₂ st4 else (false, st4)
          else (false, st3)
        else (false, st2)
      else (false, st1)
    else (false, st)
  | _, _ => (false, st)

/-- Rigid neutral head + spine congruence check threading `Store`. -/
def convHeadEqM (ℓ : Nat) (convFn : Val → Val → Store → Bool × Store)
    (w₁ w₂ : Val) (st : Store) : Bool × Store :=
  match w₁, w₂ with
  | .neutral h₁ sp₁, .neutral h₂ sp₂ =>
    let (hRes, st₁) := convHeadOnlyM ℓ convFn h₁ h₂ st
    if hRes then all2ListStore convFn sp₁ sp₂ st₁ else (false, st₁)
  | _, _ => (false, st)

/-- Whether `v` is a saturated zero-index structure constructor for `(pos, 0, 0)` with `nfields` ordinary fields. -/
def isMatchingStructCtor (pos nfields : Nat) : Val → Bool
  | .neutral (.ctor p s c _ _ fds rec) [] =>
    p == pos && s == 0 && c == 0 && fds.size == nfields && rec.isEmpty
  | _ => false

/-- Wildcard (lazy delta, neutral congruence, structure η) conversion branch threading `Store`. -/
def convWildcardM (kE : KEnv) (ℓ : Nat)
    (evalFn : KExpr → VEnv → StoreM Val)
    (applyFn : Val → Val → StoreM Val)
    (whnfFn : Val → StoreM Val)
    (inferValFn : Val → StoreM Val)
    (convFn : Val → Val → Store → Bool × Store)
    (w₁ w₂ : Val) (st : Store) : Bool × Store :=
  match getDefInfo kE w₁, getDefInfo kE w₂ with
  | some (pos₁, fls₁, val₁, h₁, sp₁), some (pos₂, fls₂, val₂, h₂, sp₂) =>
    let (sameHead, st0) : Bool × Store :=
      if pos₁ == pos₂ && kLevelsEq ℓ fls₁ fls₂ then
        all2ListStore convFn sp₁ sp₂ st
      else (false, st)
    if sameHead then (true, st0)
    else if h₁ > h₂ then
      match evalFn val₁ (VEnv.mk fls₁ []) st0 with
      | some (vb, st1) =>
        match foldrSpineMStore applyFn vb sp₁ st1 with
        | some (w₁', st2) => convFn w₁' w₂ st2
        | none => (false, st1)
      | none => (false, st0)
    else if h₂ > h₁ then
      match evalFn val₂ (VEnv.mk fls₂ []) st0 with
      | some (vb, st1) =>
        match foldrSpineMStore applyFn vb sp₂ st1 with
        | some (w₂', st2) => convFn w₁ w₂' st2
        | none => (false, st1)
      | none => (false, st0)
    else
      match evalFn val₁ (VEnv.mk fls₁ []) st0 with
      | some (vb₁, st1) =>
        match foldrSpineMStore applyFn vb₁ sp₁ st1 with
        | some (w₁', st2) =>
          match evalFn val₂ (VEnv.mk fls₂ []) st2 with
          | some (vb₂, st3) =>
            match foldrSpineMStore applyFn vb₂ sp₂ st3 with
            | some (w₂', st4) => convFn w₁' w₂' st4
            | none => (false, st3)
          | none => (false, st2)
        | none => (false, st1)
      | none => (false, st0)
  | some (_, fls₁, val₁, _, sp₁), none =>
    match evalFn val₁ (VEnv.mk fls₁ []) st with
    | some (vb, st1) =>
      match foldrSpineMStore applyFn vb sp₁ st1 with
      | some (w₁', st2) => convFn w₁' w₂ st2
      | none => (false, st1)
    | none => (false, st)
  | none, some (_, fls₂, val₂, _, sp₂) =>
    match evalFn val₂ (VEnv.mk fls₂ []) st with
    | some (vb, st1) =>
      match foldrSpineMStore applyFn vb sp₂ st1 with
      | some (w₂', st2) => convFn w₁ w₂' st2
      | none => (false, st1)
    | none => (false, st)
  | none, none =>
    let (hEq, st1) := convHeadEqM ℓ convFn w₁ w₂ st
    if hEq then (true, st1)
    else
      match w₁, w₂ with
      | .neutral (.natLit np num) [], .neutral (.ctor p 0 _ _ _ _ _) [] =>
        if np == p then convFn (natLitExpand1 np num) w₂ st1 else (false, st1)
      | .neutral (.ctor p 0 _ _ _ _ _) [], .neutral (.natLit np num) [] =>
        if np == p then convFn w₁ (natLitExpand1 np num) st1 else (false, st1)
      | .neutral (.strLit _ _) _, .neutral (.strLit _ _) _ =>
        (false, st1)
      | .neutral (.strLit sp₁ s₁) spA₁, _ =>
        match evalFn (sp₁.expand s₁) (VEnv.mk #[] []) st1 with
        | some (ve, st2) =>
          match foldrSpineMStore applyFn ve spA₁ st2 with
          | some (w₁', st3) => convFn w₁' w₂ st3
          | none => (false, st2)
        | none => (false, st1)
      | _, .neutral (.strLit sp₂ s₂) spA₂ =>
        match evalFn (sp₂.expand s₂) (VEnv.mk #[] []) st1 with
        | some (ve, st2) =>
          match foldrSpineMStore applyFn ve spA₂ st2 with
          | some (w₂', st3) => convFn w₁ w₂' st3
          | none => (false, st2)
        | none => (false, st1)
      | _, _ =>
        match inferValFn w₁ st1 with
        | some (t₁, st2) =>
          match inferValFn w₂ st2 with
          | some (t₂, st3) =>
            match whnfFn t₁ st3 with
            | some (.neutral (.ind pos s fls vps _) [], st4) =>
              if s == 0 then
                match kE[pos]? with
                | some (.inductive kI) =>
                  if kI.isStructure then
                    let (tyEq, st5) := convFn (.neutral (.ind pos 0 fls vps #[]) []) t₂ st4
                    if tyEq then
                      match kI.ctors[0]?.bind (·[0]?) with
                      | some kc =>
                        if kc.ordinary.isEmpty then (true, st5)
                        else if isMatchingStructCtor pos kc.ordinary.size w₁ ||
                            isMatchingStructCtor pos kc.ordinary.size w₂ then
                          let ps₁ := Array.ofFn fun f : Fin kc.ordinary.size =>
                            Val.neutral (.structProj pos 0 f.val fls vps w₁) []
                          let ps₂ := Array.ofFn fun f : Fin kc.ordinary.size =>
                            Val.neutral (.structProj pos 0 f.val fls vps w₂) []
                          all2ArrStore convFn ps₁ ps₂ st5
                        else (false, st5)
                      | none => (false, st5)
                    else (false, st5)
                  else (false, st4)
                | _ => (false, st4)
              else (false, st4)
            | some (_, st4) => (false, st4)
            | none => (false, st3)
          | none => (false, st2)
        | none => (false, st1)

/-! ### Memoised fuel-indexed value-based kernel (`evalM`, `applyM`, `whnfM`, `inferValM`,
`inferOnlyM`, `convM`, `quoteM`, `inferM`) -/

mutual

/-- Memoised evaluation of a `KExpr` in a value environment `ρ` (twin of `nbe.rs::eval`). -/
def evalM (kE : KEnv) (ka : KAccel) (ℓ : Nat) : Nat → KExpr → VEnv → StoreM Val
  | 0, _, _, _ => none
  | fuel + 1, e, ρ, st =>
    withCache (shouldCacheEval e) (·.evalCache) (fun s m => { s with evalCache := m }) (e, ρ)
      (match e with
      | .bvar idx => StoreM.ofOption ρ.values[idx]?
      | .sort fl => pure (.sort (fl.inst ρ.levels))
      | .const pos fls => pure (.neutral (.const pos (fls.map (·.inst ρ.levels))) [])
      | .ind pos s fls ps is => do
        let vps ← mapMStore (evalM kE ka ℓ fuel · ρ) ps
        let vis ← mapMStore (evalM kE ka ℓ fuel · ρ) is
        pure (.neutral (.ind pos s (fls.map (·.inst ρ.levels)) vps vis) [])
      | .ctor pos s c fls ps fds recFds => do
        let vps ← mapMStore (evalM kE ka ℓ fuel · ρ) ps
        let vfds ← mapMStore (evalM kE ka ℓ fuel · ρ) fds
        let vrec ← mapMStore (evalM kE ka ℓ fuel · ρ) recFds
        pure (.neutral (.ctor pos s c (fls.map (·.inst ρ.levels)) vps vfds vrec) [])
      | .recr pos s fls fl ps ms mins is maj => do
        let vps ← mapMStore (evalM kE ka ℓ fuel · ρ) ps
        let vms ← mapMStore (evalM kE ka ℓ fuel · ρ) ms
        let vmins ← mapMStore (evalM kE ka ℓ fuel · ρ) mins
        let vis ← mapMStore (evalM kE ka ℓ fuel · ρ) is
        let vmaj ← evalM kE ka ℓ fuel maj ρ
        pure (.neutral (.recr pos s (fls.map (·.inst ρ.levels)) (fl.inst ρ.levels)
          vps vms vmins vis vmaj) [])
      | .quot pos fl α r => do
        let vα ← evalM kE ka ℓ fuel α ρ
        let vr ← evalM kE ka ℓ fuel r ρ
        pure (.neutral (.quot pos (fl.inst ρ.levels) vα vr) [])
      | .quotMk pos fl α r a => do
        let vα ← evalM kE ka ℓ fuel α ρ
        let vr ← evalM kE ka ℓ fuel r ρ
        let va ← evalM kE ka ℓ fuel a ρ
        pure (.neutral (.quotMk pos (fl.inst ρ.levels) vα vr va) [])
      | .quotLift pos fl₁ fl₂ α r β f h a => do
        let vα ← evalM kE ka ℓ fuel α ρ
        let vr ← evalM kE ka ℓ fuel r ρ
        let vβ ← evalM kE ka ℓ fuel β ρ
        let vf ← evalM kE ka ℓ fuel f ρ
        let vh ← evalM kE ka ℓ fuel h ρ
        let va ← evalM kE ka ℓ fuel a ρ
        pure (.neutral (.quotLift pos (fl₁.inst ρ.levels) (fl₂.inst ρ.levels)
          vα vr vβ vf vh va) [])
      | .quotInd pos fl α r β f a => do
        let vα ← evalM kE ka ℓ fuel α ρ
        let vr ← evalM kE ka ℓ fuel r ρ
        let vβ ← evalM kE ka ℓ fuel β ρ
        let vf ← evalM kE ka ℓ fuel f ρ
        let va ← evalM kE ka ℓ fuel a ρ
        pure (.neutral (.quotInd pos (fl.inst ρ.levels) vα vr vβ vf va) [])
      | .natLit np num => pure (.neutral (.natLit np num) [])
      | .strLit sp str => pure (.neutral (.strLit sp str) [])
      | .proj pu p s fi e => do
        let ve ← evalM kE ka ℓ fuel e ρ
        pure (.neutral (.proj pu p s fi ve) [])
      | .app f a => do
        let vf ← evalM kE ka ℓ fuel f ρ
        let va ← evalM kE ka ℓ fuel a ρ
        applyM kE ka ℓ fuel vf va
      | .lam dom body => pure (.lam dom ρ body)
      | .forallE dom body => pure (.pi dom ρ body)
      | .letE _ val body => do
        let vv ← evalM kE ka ℓ fuel val ρ
        evalM kE ka ℓ fuel body (ρ.push vv)) st

/-- Apply a value `vf` to an argument value `va` (β-reducing `.lam` immediately), threading `Store`. -/
def applyM (kE : KEnv) (ka : KAccel) (ℓ : Nat) : Nat → Val → Val → StoreM Val
  | 0, _, _, _ => none
  | fuel + 1, vf, va, st =>
    match vf with
    | .lam _ ρ body => evalM kE ka ℓ fuel body (ρ.push va) st
    | .neutral h sp => some (.neutral h (va :: sp), st)
    | _ => none

/-- Memoised weak-head normal form on values. -/
def whnfM (kE : KEnv) (ka : KAccel) (ℓ : Nat) : Nat → Bool → Nat → Val → StoreM Val
  | 0, _, _, _, _ => none
  | fuel + 1, unfoldDelta, depth, v, st =>
    withCache (shouldCacheWhnf ka unfoldDelta v) (·.whnfCache) (fun s m => { s with whnfCache := m })
      (unfoldDelta, depth, v)
      (match v with
      | .neutral h sp =>
        match h with
        | .const pos fls => fun st0 =>
          let fallback (stF : Store) : Option (Val × Store) :=
            if unfoldDelta then
              match kE[pos]? with
              | some (.def _ _ val _) =>
                (do
                  let vb ← evalM kE ka ℓ fuel val (VEnv.mk fls [])
                  let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vb sp
                  whnfM kE ka ℓ fuel unfoldDelta depth v') stF
              | _ => some (v, stF)
            else some (v, stF)
          if ka.isBinOp pos && fls.isEmpty then
            match ka.natPos?, splitFirstTwoArgs sp with
            | some natPos, some (va, vb, rest) =>
              match whnfM kE ka ℓ fuel true depth va st0 with
              | some (wa, st1) =>
                match valToNat? natPos wa with
                | some a =>
                  match whnfM kE ka ℓ fuel true depth vb st1 with
                  | some (wb, st2) =>
                    match valToNat? natPos wb with
                    | some b =>
                      match ka.evalBinOp pos a b with
                      | some out =>
                        (do
                          let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) (evalAccelBinOpVal out) rest
                          whnfM kE ka ℓ fuel unfoldDelta depth v') st2
                      | none => fallback st2
                    | none => fallback st2
                  | none => fallback st1
                | none => fallback st1
              | none => fallback st0
            | _, _ => fallback st0
          else fallback st0
        | .strLit spStr str =>
          if unfoldDelta then do
            let ve ← evalM kE ka ℓ fuel (spStr.expand str) (VEnv.mk #[] [])
            let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) ve sp
            whnfM kE ka ℓ fuel unfoldDelta depth v'
          else pure v
        | .proj _ pos s fi vmaj => do
          let maj' ← whnfM kE ka ℓ fuel true depth vmaj
          match maj' with
          | .neutral (.ctor pos' s' c' _ _ vfds vrec) [] =>
            if pos' == pos && s' == s && c' == 0 then
              let vf? := match fi with
                | .inl f => vfds[f]?
                | .inr r => vrec[r]?
              match vf? with
              | some vf => do
                let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vf sp
                whnfM kE ka ℓ fuel unfoldDelta depth v'
              | none => pure v
            else pure v
          | _ => pure v
        | .structProj pos s f fls vps vmaj => do
          let maj' ← whnfM kE ka ℓ fuel true depth vmaj
          match maj' with
          | .neutral (.ctor pos' s' c' _ _ vfds _) [] =>
            if pos' == pos && s' == s && c' == 0 then
              match vfds[f]? with
              | some vf => do
                let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vf sp
                whnfM kE ka ℓ fuel unfoldDelta depth v'
              | none => pure v
            else pure v
          | _ => pure v
        | .quotLift pos _ _ _ _ _ vf _ va => do
          let qa' ← whnfM kE ka ℓ fuel true depth va
          match qa' with
          | .neutral (.quotMk pos' _ _ _ a) [] =>
            if pos' == pos then do
              let vr ← applyM kE ka ℓ fuel vf a
              let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vr sp
              whnfM kE ka ℓ fuel unfoldDelta depth v'
            else pure v
          | _ => pure v
        | .quotInd pos _ _ _ _ vf va => do
          let qa' ← whnfM kE ka ℓ fuel true depth va
          match qa' with
          | .neutral (.quotMk pos' _ _ _ a) [] =>
            if pos' == pos then do
              let vr ← applyM kE ka ℓ fuel vf a
              let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vr sp
              whnfM kE ka ℓ fuel unfoldDelta depth v'
            else pure v
          | _ => pure v
        | .recr pos sNat fls fl vps vms vmins vis vmaj =>
          match kE[pos]? with
          | some (.inductive kI) =>
            match sNat with
            | .inl s₀ => fun st0 =>
              if kI.isK && s₀ == 0 then
                match kI.ctors[0]?.bind (·[0]?) with
                | some kc =>
                  match mapMStore (evalM kE ka ℓ fuel · (VEnv.mk fls vps.toList.reverse))
                      kc.targetIndices st0 with
                  | some (ctorIs, stA) =>
                    let (eqOk, stB) := all2ArrStore (convM kE ka ℓ fuel depth) vis ctorIs stA
                    if eqOk then
                      match vmins[kI.minorIdx (.inl 0) 0]? with
                      | some vmin =>
                        (do
                          let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vmin sp
                          whnfM kE ka ℓ fuel unfoldDelta depth v') stB
                      | none => some (v, stB)
                    else some (v, stB)
                  | none => some (v, st0)
                | none => some (v, st0)
              else
                (do
                  let majRaw ← whnfM kE ka ℓ fuel true depth vmaj
                  let maj' := match majRaw with
                    | .neutral (.natLit np num) [] =>
                      if np == pos && s₀ == 0 then natLitExpand1 np num else majRaw
                    | _ => majRaw
                  match maj' with
                  | .neutral (.ctor pos' s' c _ _ vfds vrec) [] =>
                    if pos' == pos && s' == s₀ then
                      match kI.ctors[s₀]?.bind (·[c]?), vmins[kI.minorIdx (.inl s₀) c]? with
                      | some kc, some vmin =>
                        if vfds.size == kc.ordinary.size && vrec.size == kc.recursive.size then do
                          let psRev := vps.toList.reverse
                          let fdsRev := vfds.toList.reverse
                          let msRev := vms.toList.reverse
                          let minsRev := vmins.toList.reverse
                          let ihs ← mapMStore (fun idx : Fin kc.recursive.size => do
                            let krf := kc.recursive[idx]
                            let r := vrec[idx.val]!
                            if krf.tele.isEmpty then
                              let ihIs ← mapMStore
                                (evalM kE ka ℓ fuel · (VEnv.mk fls (fdsRev ++ psRev))) krf.indices
                              pure (Val.neutral (.recr pos krf.target fls fl vps vms vmins ihIs r) [])
                            else
                              let ihExpr := mkRecIHExpr pos kI.nlevels kI.params.size
                                vms.size vmins.size vfds.size krf.target krf.tele krf.indices
                              let ihEnv := VEnv.mk (fls.push fl)
                                (fdsRev ++ psRev ++ [r] ++ minsRev ++ msRev)
                              evalM kE ka ℓ fuel ihExpr ihEnv)
                            (Array.ofFn fun idx : Fin kc.recursive.size => idx)
                          let r1 ← foldlMStore (applyM kE ka ℓ fuel) vmin vfds
                          let r2 ← foldlMStore (applyM kE ka ℓ fuel) r1 vrec
                          let r3 ← foldlMStore (applyM kE ka ℓ fuel) r2 ihs
                          let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) r3 sp
                          whnfM kE ka ℓ fuel unfoldDelta depth v'
                        else pure v
                      | _, _ => pure v
                    else pure v
                  | _ =>
                    if kI.isStructure && s₀ == 0 && !kLevelEq ℓ (kI.level.inst fls) .zero then
                      match kI.ctors[0]?.bind (·[0]?), vmins[0]? with
                      | some kc, some vmin => do
                        let projs := Array.ofFn fun f : Fin kc.ordinary.size =>
                          Val.neutral (.structProj pos 0 f.val fls vps maj') []
                        let r1 ← foldlMStore (applyM kE ka ℓ fuel) vmin projs
                        let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) r1 sp
                        whnfM kE ka ℓ fuel unfoldDelta depth v'
                      | _, _ => pure v
                    else pure v) st0
            | .inr a =>
              match kI.auxSorts[a]? with
              | some kaux =>
                match kE[kaux.containerPos]? with
                | some (.inductive kIa) => fun st0 =>
                  let (kHit?, st1) : Option Val × Store :=
                    match kIa.ctors[kaux.sort]? with
                    | some ctors =>
                      if ctors.size == 1 then
                        let kcA := ctors[0]!
                        match kaux.ctors[0]? with
                        | some kac =>
                          let auxLs := kaux.levels.map (·.inst fls)
                          if kcA.ordinary.isEmpty && kcA.recursive.isEmpty &&
                              kac.ihFieldPos.isEmpty &&
                              kLevelEq ℓ (kIa.level.inst auxLs) .zero then
                            match mapMStore (evalM kE ka ℓ fuel · (VEnv.mk fls vps.toList.reverse))
                                kaux.params st0 with
                            | some (vauxPs, stA) =>
                              match mapMStore (evalM kE ka ℓ fuel · (VEnv.mk auxLs vauxPs.toList.reverse))
                                  kcA.targetIndices stA with
                              | some (ctorIs, stB) =>
                                let (eqOk, stC) := all2ArrStore (convM kE ka ℓ fuel depth) vis ctorIs stB
                                if eqOk then (vmins[kI.minorIdx (.inr a) 0]?, stC)
                                else (none, stC)
                              | none => (none, stA)
                            | none => (none, st0)
                          else (none, st0)
                        | none => (none, st0)
                      else (none, st0)
                    | none => (none, st0)
                  match kHit? with
                  | some vmin =>
                    (do
                      let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vmin sp
                      whnfM kE ka ℓ fuel unfoldDelta depth v') st1
                  | none =>
                    (do
                      let maj' ← whnfM kE ka ℓ fuel true depth vmaj
                      match maj' with
                      | .neutral (.ctor cPos cSort c _ _ vfds vrec) [] =>
                        if cPos == kaux.containerPos && cSort == kaux.sort then
                          match kaux.ctors[c]?, vmins[kI.minorIdx (.inr a) c]? with
                          | some kac, some vmin =>
                            if vfds.size == kac.ctorNfields && vrec.size == kac.ctorNrecFields then do
                              let psRev := vps.toList.reverse
                              let fdsRev := vfds.toList.reverse
                              let recRev := vrec.toList.reverse
                              let msRev := vms.toList.reverse
                              let minsRev := vmins.toList.reverse
                              let ihs ← mapMStore (fun idx : Fin kac.ihFieldPos.size => do
                                let fp := kac.ihFieldPos[idx]
                                let target ← StoreM.ofOption kac.ihTarget[idx.val]?
                                let tele ← StoreM.ofOption kac.ihTele[idx.val]?
                                let idxs ← StoreM.ofOption kac.ihIndices[idx.val]?
                                let r ← StoreM.ofOption (if fp < vfds.size then vfds[fp]? else vrec[fp - vfds.size]?)
                                if tele.isEmpty then
                                  let ihIs ← mapMStore
                                    (evalM kE ka ℓ fuel · (VEnv.mk fls (recRev ++ fdsRev ++ psRev))) idxs
                                  pure (Val.neutral (.recr pos target fls fl vps vms vmins ihIs r) [])
                                else
                                  let ihExpr := mkRecIHExpr pos kI.nlevels kI.params.size
                                    vms.size vmins.size (vfds.size + vrec.size) target tele idxs
                                  let ihEnv := VEnv.mk (fls.push fl)
                                    (recRev ++ fdsRev ++ psRev ++ [r] ++ minsRev ++ msRev)
                                  evalM kE ka ℓ fuel ihExpr ihEnv)
                                (Array.ofFn fun idx : Fin kac.ihFieldPos.size => idx)
                              let r1 ← foldlMStore (applyM kE ka ℓ fuel) vmin vfds
                              let r2 ← foldlMStore (applyM kE ka ℓ fuel) r1 vrec
                              let r3 ← foldlMStore (applyM kE ka ℓ fuel) r2 ihs
                              let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) r3 sp
                              whnfM kE ka ℓ fuel unfoldDelta depth v'
                            else pure v
                          | _, _ => pure v
                        else pure v
                      | _ =>
                        if kIa.isStructure && kaux.sort == 0 &&
                            !kLevelEq ℓ (kIa.level.inst (kaux.levels.map (fun l : FLevel => l.inst fls))) .zero then
                          match (kIa.ctors[0]?.bind (·[0]?) : Option KCtor),
                                (kaux.ctors[0]? : Option KAuxCtor),
                                (vmins[kI.minorIdx (.inr a) 0]? : Option Val) with
                          | some kcA, some kac, some vmin =>
                            if kcA.ordinary.size == kac.ctorNfields && kac.ctorNrecFields == 0 then do
                              let auxLs := kaux.levels.map (fun l : FLevel => l.inst fls)
                              let vauxPs ← mapMStore
                                (evalM kE ka ℓ fuel · (VEnv.mk fls vps.toList.reverse)) kaux.params
                              let projs := Array.ofFn fun f : Fin kcA.ordinary.size =>
                                Val.neutral (.structProj kaux.containerPos 0 f.val auxLs vauxPs maj') []
                              let psRev := vps.toList.reverse
                              let fdsRev := projs.toList.reverse
                              let msRev := vms.toList.reverse
                              let minsRev := vmins.toList.reverse
                              let ihs ← mapMStore (fun idx : Fin kac.ihFieldPos.size => do
                                let fp := kac.ihFieldPos[idx]
                                let target ← StoreM.ofOption kac.ihTarget[idx.val]?
                                let tele ← StoreM.ofOption kac.ihTele[idx.val]?
                                let idxs ← StoreM.ofOption kac.ihIndices[idx.val]?
                                let r ← StoreM.ofOption projs[fp]?
                                if tele.isEmpty then
                                  let ihIs ← mapMStore
                                    (evalM kE ka ℓ fuel · (VEnv.mk fls (fdsRev ++ psRev))) idxs
                                  pure (Val.neutral (.recr pos target fls fl vps vms vmins ihIs r) [])
                                else
                                  let ihExpr := mkRecIHExpr pos kI.nlevels kI.params.size
                                    vms.size vmins.size projs.size target tele idxs
                                  let ihEnv := VEnv.mk (fls.push fl)
                                    (fdsRev ++ psRev ++ [r] ++ minsRev ++ msRev)
                                  evalM kE ka ℓ fuel ihExpr ihEnv)
                                (Array.ofFn fun idx : Fin kac.ihFieldPos.size => idx)
                              let r1 ← foldlMStore (applyM kE ka ℓ fuel) vmin projs
                              let r2 ← foldlMStore (applyM kE ka ℓ fuel) r1 ihs
                              let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) r2 sp
                              whnfM kE ka ℓ fuel unfoldDelta depth v'
                            else pure v
                          | _, _, _ => pure v
                        else pure v) st1
                | _ => pure v
              | none => pure v
          | _ => pure v
        | _ => pure v
      | _ => pure v) st

/-- Memoised conditional infer-only on a runtime value `v`. -/
def inferValM (kE : KEnv) (ka : KAccel) (ℓ : Nat) : Nat → Nat → Val → StoreM Val
  | 0, _, _, _ => none
  | fuel + 1, depth, v, st =>
    withCache (shouldCacheInferVal v) (·.inferValCache) (fun s m => { s with inferValCache := m })
      (depth, v)
      (match v with
      | .sort fl => pure (.sort fl.succ)
      | .lam dom ρ body => do
        let vd ← evalM kE ka ℓ fuel dom ρ
        pure (.lamType vd ρ body)
      | .pi dom ρ body => do
        let td ← inferOnlyM kE ka ℓ fuel depth dom ρ
        let wtd ← whnfM kE ka ℓ fuel true depth td
        match wtd with
        | .sort u => do
          let vd ← evalM kE ka ℓ fuel dom ρ
          let tb ← inferOnlyM kE ka ℓ fuel (depth + 1) body (ρ.push (.neutral (.var depth vd) []))
          let wtb ← whnfM kE ka ℓ fuel true (depth + 1) tb
          match wtb with
          | .sort w => pure (.sort (u.imax w))
          | _ => StoreM.fail
        | _ => StoreM.fail
      | .lamType vd ρ body => do
        let td ← inferValM kE ka ℓ fuel depth vd
        let wtd ← whnfM kE ka ℓ fuel true depth td
        match wtd with
        | .sort u => do
          let tbt ← inferOnlyM kE ka ℓ fuel (depth + 1) body (ρ.push (.neutral (.var depth vd) []))
          let tB ← inferValM kE ka ℓ fuel (depth + 1) tbt
          let wtB ← whnfM kE ka ℓ fuel true (depth + 1) tB
          match wtB with
          | .sort w => pure (.sort (u.imax w))
          | _ => StoreM.fail
        | _ => StoreM.fail
      | .neutral h sp => do
        let thM : StoreM Val :=
          match h with
          | .var _ ty => pure ty
          | .const pos fls => do
            let (_, ty) ← StoreM.ofOption (getConstType kE pos)
            evalM kE ka ℓ fuel ty (VEnv.mk fls [])
          | .ind pos _ fls _ _ =>
            match kE[pos]? with
            | some (.inductive kI) => pure (.sort (kI.level.inst fls))
            | _ => StoreM.fail
          | .ctor pos s c fls vps vfds _ =>
            match kE[pos]? with
            | some (.inductive kI) => do
              let kc ← StoreM.ofOption (kI.ctors[s]?.bind (·[c]?))
              let vis ← mapMStore
                (evalM kE ka ℓ fuel · (VEnv.mk fls (vfds.toList.reverse ++ vps.toList.reverse)))
                kc.targetIndices
              pure (.neutral (.ind pos s fls vps vis) [])
            | _ => StoreM.fail
          | .recr pos sNat _ _ _ vms _ vis vmaj =>
            match kE[pos]? with
            | some (.inductive kI) => do
              let motive ← StoreM.ofOption vms[kI.motiveIdx sNat]?
              let r1 ← foldlMStore (applyM kE ka ℓ fuel) motive vis
              applyM kE ka ℓ fuel r1 vmaj
            | _ => StoreM.fail
          | .structProj pos s f fls vps vmaj =>
            match kE[pos]? with
            | some (.inductive kI) => do
              let kc ← StoreM.ofOption (kI.ctors[s]?.bind (·[0]?))
              let fd ← StoreM.ofOption kc.ordinary[f]?
              let prevProjs := Array.ofFn fun i : Fin f =>
                Val.neutral (.structProj pos s i.val fls vps vmaj) []
              evalM kE ka ℓ fuel fd.type (VEnv.mk fls (prevProjs.toList.reverse ++ vps.toList.reverse))
            | _ => StoreM.fail
          | .quot _ fl _ _ => pure (.sort fl)
          | .quotMk pos fl vα vr _ => pure (.neutral (.quot pos fl vα vr) [])
          | .quotLift _ _ _ _ _ vβ _ _ _ => pure vβ
          | .quotInd _ _ _ _ vβ _ va => applyM kE ka ℓ fuel vβ va
          | .natLit np _ => pure (.neutral (.ind np 0 #[] #[] #[]) [])
          | .strLit spStr _ =>
            match ka.strPos? with
            | some sa =>
              if sa.pos == spStr then evalM kE ka ℓ fuel sa.stringType (VEnv.mk #[] [])
              else StoreM.fail
            | none => StoreM.fail
          | .proj pu p s fi vmaj => do
            let tmaj ← inferValM kE ka ℓ fuel depth vmaj
            let wtmaj ← whnfM kE ka ℓ fuel true depth tmaj
            match wtmaj with
            | .neutral (.ind p' s' fls vps vis) [] =>
              StoreM.guard (p' == p && s' == s && vis.isEmpty)
              let some (.inductive kI) := kE[p]? | StoreM.fail
              let some cs := kI.ctors[s]? | StoreM.fail
              StoreM.guard (cs.size == 1)
              let some mb := kProjMotiveBody pu p s kI cs[0]! fls fi | StoreM.fail
              evalM kE ka ℓ fuel mb (VEnv.mk (FLevel.params ℓ) (vmaj :: vps.toList.reverse))
            | _ => StoreM.fail
        let th ← thM
        foldrSpineMStore (fun tf va =>
          match tf with
          | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel depth body' (ρ'.push va)
          | _ => do
            let wtf ← whnfM kE ka ℓ fuel true depth tf
            match wtf with
            | .pi _ ρ' body' => evalM kE ka ℓ fuel body' (ρ'.push va)
            | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel depth body' (ρ'.push va)
            | _ => StoreM.fail) th sp) st

/-- Memoised conditional infer-only on a `KExpr` in `ρ`. -/
def inferOnlyM (kE : KEnv) (ka : KAccel) (ℓ : Nat) : Nat → Nat → KExpr → VEnv → StoreM Val
  | 0, _, _, _, _ => none
  | fuel + 1, depth, e, ρ, st =>
    withCache (shouldCacheInfer e) (·.inferOnlyCache) (fun s m => { s with inferOnlyCache := m })
      (depth, e, ρ)
      (match e with
      | .bvar idx => do
        let v ← StoreM.ofOption ρ.values[idx]?
        inferValM kE ka ℓ fuel depth v
      | .sort fl => pure (.sort (fl.inst ρ.levels).succ)
      | .lam dom body => do
        let vd ← evalM kE ka ℓ fuel dom ρ
        pure (.lamType vd ρ body)
      | .forallE dom body => do
        let td ← inferOnlyM kE ka ℓ fuel depth dom ρ
        let wtd ← whnfM kE ka ℓ fuel true depth td
        match wtd with
        | .sort u => do
          let vd ← evalM kE ka ℓ fuel dom ρ
          let tb ← inferOnlyM kE ka ℓ fuel (depth + 1) body (ρ.push (.neutral (.var depth vd) []))
          let wtb ← whnfM kE ka ℓ fuel true (depth + 1) tb
          match wtb with
          | .sort w => pure (.sort (u.imax w))
          | _ => StoreM.fail
        | _ => StoreM.fail
      | .letE _ val body => do
        let vv ← evalM kE ka ℓ fuel val ρ
        inferOnlyM kE ka ℓ fuel depth body (ρ.push vv)
      | .app f a => do
        let tf ← inferOnlyM kE ka ℓ fuel depth f ρ
        let va ← evalM kE ka ℓ fuel a ρ
        match tf with
        | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel depth body' (ρ'.push va)
        | _ => do
          let wtf ← whnfM kE ka ℓ fuel true depth tf
          match wtf with
          | .pi _ ρ' body' => evalM kE ka ℓ fuel body' (ρ'.push va)
          | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel depth body' (ρ'.push va)
          | _ => StoreM.fail
      | .const pos fls => do
        let (_, ty) ← StoreM.ofOption (getConstType kE pos)
        evalM kE ka ℓ fuel ty (VEnv.mk (fls.map (·.inst ρ.levels)) [])
      | .ind pos _ fls _ _ =>
        match kE[pos]? with
        | some (.inductive kI) => pure (.sort (kI.level.inst (fls.map (·.inst ρ.levels))))
        | _ => StoreM.fail
      | .ctor pos s c fls ps fds _ =>
        match kE[pos]? with
        | some (.inductive kI) => do
          let kc ← StoreM.ofOption (kI.ctors[s]?.bind (·[c]?))
          let ls' := fls.map (·.inst ρ.levels)
          let vps ← mapMStore (evalM kE ka ℓ fuel · ρ) ps
          let vfds ← mapMStore (evalM kE ka ℓ fuel · ρ) fds
          let vis ← mapMStore
            (evalM kE ka ℓ fuel · (VEnv.mk ls' (vfds.toList.reverse ++ vps.toList.reverse)))
            kc.targetIndices
          pure (.neutral (.ind pos s ls' vps vis) [])
        | _ => StoreM.fail
      | .recr pos sNat _ _ _ ms _ is maj =>
        match kE[pos]? with
        | some (.inductive kI) => do
          let mExpr ← StoreM.ofOption ms[kI.motiveIdx sNat]?
          let vm ← evalM kE ka ℓ fuel mExpr ρ
          let vis ← mapMStore (evalM kE ka ℓ fuel · ρ) is
          let vmaj ← evalM kE ka ℓ fuel maj ρ
          let r1 ← foldlMStore (applyM kE ka ℓ fuel) vm vis
          applyM kE ka ℓ fuel r1 vmaj
        | _ => StoreM.fail
      | .quot _ fl _ _ => pure (.sort (fl.inst ρ.levels))
      | .quotMk pos fl α r _ => do
        let vα ← evalM kE ka ℓ fuel α ρ
        let vr ← evalM kE ka ℓ fuel r ρ
        pure (.neutral (.quot pos (fl.inst ρ.levels) vα vr) [])
      | .quotLift _ _ _ _ _ β _ _ _ => evalM kE ka ℓ fuel β ρ
      | .quotInd _ _ _ _ β _ a => do
        let vβ ← evalM kE ka ℓ fuel β ρ
        let va ← evalM kE ka ℓ fuel a ρ
        applyM kE ka ℓ fuel vβ va
      | .natLit np _ => pure (.neutral (.ind np 0 #[] #[] #[]) [])
      | .strLit spStr _ =>
        match ka.strPos? with
        | some sa =>
          if sa.pos == spStr then evalM kE ka ℓ fuel sa.stringType (VEnv.mk #[] [])
          else StoreM.fail
        | none => StoreM.fail
      | .proj pu p s fi e => do
        let tmaj ← inferOnlyM kE ka ℓ fuel depth e ρ
        let wtmaj ← whnfM kE ka ℓ fuel true depth tmaj
        match wtmaj with
        | .neutral (.ind p' s' fls vps vis) [] =>
          StoreM.guard (p' == p && s' == s && vis.isEmpty)
          let some (.inductive kI) := kE[p]? | StoreM.fail
          let some cs := kI.ctors[s]? | StoreM.fail
          StoreM.guard (cs.size == 1)
          let some mb := kProjMotiveBody pu p s kI cs[0]! fls fi | StoreM.fail
          let vmaj ← evalM kE ka ℓ fuel e ρ
          evalM kE ka ℓ fuel mb (VEnv.mk (FLevel.params ℓ) (vmaj :: vps.toList.reverse))
        | _ => StoreM.fail) st

/-- Memoised strong definitional equality (`DefEqSpec`) on runtime values `v₁, v₂`.
Checks `equalCache` (symmetric lookup) before WHNF, including at opened lambda body roots
(removable check #4), and caches every proved equality pair `(depth, v₁, v₂)`. -/
def convM (kE : KEnv) (ka : KAccel) (ℓ : Nat) : Nat → Nat → Val → Val → Store → Bool × Store
  | 0, _, _, _, st => (false, st)
  | fuel + 1, depth, v₁, v₂, st =>
    withConvCache depth v₁ v₂ (fun st =>
      match whnfM kE ka ℓ fuel false depth v₁ st with
        | none => (false, st)
        | some (w₁, st1) =>
          match whnfM kE ka ℓ fuel false depth v₂ st1 with
          | none => (false, st1)
          | some (w₂, st2) =>
            if w₁ == w₂ then (true, st2)
            else
              match w₁, w₂ with
              | .sort l₁, .sort l₂ => (kLevelEq ℓ l₁ l₂, st2)
              | .pi d₁ ρ₁ b₁, .pi d₂ ρ₂ b₂ =>
                match evalM kE ka ℓ fuel d₁ ρ₁ st2 with
                | none => (false, st2)
                | some (vd₁, st3) =>
                  match evalM kE ka ℓ fuel d₂ ρ₂ st3 with
                  | none => (false, st3)
                  | some (vd₂, st4) =>
                    let (domOk, st5) := convM kE ka ℓ fuel depth vd₁ vd₂ st4
                    if domOk then
                      let x := Val.neutral (.var depth vd₁) []
                      match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st5 with
                      | none => (false, st5)
                      | some (vb₁, st6) =>
                        match evalM kE ka ℓ fuel b₂ (ρ₂.push x) st6 with
                        | none => (false, st6)
                        | some (vb₂, st7) => convM kE ka ℓ fuel (depth + 1) vb₁ vb₂ st7
                    else (false, st5)
              | .pi d₁ ρ₁ b₁, .lamType vd₂ ρ₂ b₂ =>
                match evalM kE ka ℓ fuel d₁ ρ₁ st2 with
                | none => (false, st2)
                | some (vd₁, st3) =>
                  let (domOk, st4) := convM kE ka ℓ fuel depth vd₁ vd₂ st3
                  if domOk then
                    let x := Val.neutral (.var depth vd₁) []
                    match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st4 with
                    | none => (false, st4)
                    | some (vb₁, st5) =>
                      match inferOnlyM kE ka ℓ fuel (depth + 1) b₂ (ρ₂.push x) st5 with
                      | none => (false, st5)
                      | some (vb₂, st6) => convM kE ka ℓ fuel (depth + 1) vb₁ vb₂ st6
                  else (false, st4)
              | .lamType vd₁ ρ₁ b₁, .pi d₂ ρ₂ b₂ =>
                match evalM kE ka ℓ fuel d₂ ρ₂ st2 with
                | none => (false, st2)
                | some (vd₂, st3) =>
                  let (domOk, st4) := convM kE ka ℓ fuel depth vd₁ vd₂ st3
                  if domOk then
                    let x := Val.neutral (.var depth vd₁) []
                    match inferOnlyM kE ka ℓ fuel (depth + 1) b₁ (ρ₁.push x) st4 with
                    | none => (false, st4)
                    | some (vb₁, st5) =>
                      match evalM kE ka ℓ fuel b₂ (ρ₂.push x) st5 with
                      | none => (false, st5)
                      | some (vb₂, st6) => convM kE ka ℓ fuel (depth + 1) vb₁ vb₂ st6
                  else (false, st4)
              | .lamType vd₁ ρ₁ b₁, .lamType vd₂ ρ₂ b₂ =>
                let (domOk, st3) := convM kE ka ℓ fuel depth vd₁ vd₂ st2
                if domOk then
                  let x := Val.neutral (.var depth vd₁) []
                  match inferOnlyM kE ka ℓ fuel (depth + 1) b₁ (ρ₁.push x) st3 with
                  | none => (false, st3)
                  | some (vb₁, st4) =>
                    match inferOnlyM kE ka ℓ fuel (depth + 1) b₂ (ρ₂.push x) st4 with
                    | none => (false, st4)
                    | some (vb₂, st5) => convM kE ka ℓ fuel (depth + 1) vb₁ vb₂ st5
                else (false, st3)
              | .lam d₁ ρ₁ b₁, .lam d₂ ρ₂ b₂ =>
                let (piOk, st3) := convProofIrrelM ℓ (inferValM kE ka ℓ fuel depth)
                  (whnfM kE ka ℓ fuel true depth) (convM kE ka ℓ fuel depth) w₁ w₂ st2
                if piOk then (true, st3)
                else
                  match evalM kE ka ℓ fuel d₁ ρ₁ st3 with
                  | none => (false, st3)
                  | some (vd₁, st4) =>
                    match evalM kE ka ℓ fuel d₂ ρ₂ st4 with
                    | none => (false, st4)
                    | some (vd₂, st5) =>
                      let (domOk, st6) := convM kE ka ℓ fuel depth vd₁ vd₂ st5
                      if domOk then
                        let x := Val.neutral (.var depth vd₁) []
                        match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st6 with
                        | none => (false, st6)
                        | some (vb₁, st7) =>
                          match evalM kE ka ℓ fuel b₂ (ρ₂.push x) st7 with
                          | none => (false, st7)
                          | some (vb₂, st8) => convM kE ka ℓ fuel (depth + 1) vb₁ vb₂ st8
                      else (false, st6)
              | .lam d₁ ρ₁ b₁, w₂ =>
                let (piOk, st3) := convProofIrrelM ℓ (inferValM kE ka ℓ fuel depth)
                  (whnfM kE ka ℓ fuel true depth) (convM kE ka ℓ fuel depth) w₁ w₂ st2
                if piOk then (true, st3)
                else
                  match getDefInfo kE w₂ with
                  | some (_, fls₂, val₂, _, sp₂) =>
                    match evalM kE ka ℓ fuel val₂ (VEnv.mk fls₂ []) st3 with
                    | none => (false, st3)
                    | some (vb, st4) =>
                      match foldrSpineMStore (applyM kE ka ℓ fuel) vb sp₂ st4 with
                      | none => (false, st4)
                      | some (w₂', st5) => convM kE ka ℓ fuel depth w₁ w₂' st5
                  | none =>
                    match evalM kE ka ℓ fuel d₁ ρ₁ st3 with
                    | none => (false, st3)
                    | some (vd₁, st4) =>
                      match inferValM kE ka ℓ fuel depth w₂ st4 with
                      | none => (false, st4)
                      | some (t₂, st5) =>
                        match whnfM kE ka ℓ fuel true depth t₂ st5 with
                        | some (.pi d₂ ρ₂ _, st6) =>
                          match evalM kE ka ℓ fuel d₂ ρ₂ st6 with
                          | none => (false, st6)
                          | some (vd₂, st7) =>
                            let (domOk, st8) := convM kE ka ℓ fuel depth vd₁ vd₂ st7
                            if domOk then
                              let x := Val.neutral (.var depth vd₁) []
                              match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st8 with
                              | none => (false, st8)
                              | some (vb₁, st9) =>
                                match applyM kE ka ℓ fuel w₂ x st9 with
                                | none => (false, st9)
                                | some (vb₂, st10) => convM kE ka ℓ fuel (depth + 1) vb₁ vb₂ st10
                            else (false, st8)
                        | some (.lamType vd₂ _ _, st6) =>
                          let (domOk, st7) := convM kE ka ℓ fuel depth vd₁ vd₂ st6
                          if domOk then
                            let x := Val.neutral (.var depth vd₁) []
                            match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st7 with
                            | none => (false, st7)
                            | some (vb₁, st8) =>
                              match applyM kE ka ℓ fuel w₂ x st8 with
                              | none => (false, st8)
                              | some (vb₂, st9) => convM kE ka ℓ fuel (depth + 1) vb₁ vb₂ st9
                          else (false, st7)
                        | some (_, st6) => (false, st6)
                        | none => (false, st5)
              | w₁, .lam _ _ _ =>
                let (piOk, st3) := convProofIrrelM ℓ (inferValM kE ka ℓ fuel depth)
                  (whnfM kE ka ℓ fuel true depth) (convM kE ka ℓ fuel depth) w₁ w₂ st2
                if piOk then (true, st3)
                else
                  match getDefInfo kE w₁ with
                  | some (_, fls₁, val₁, _, sp₁) =>
                    match evalM kE ka ℓ fuel val₁ (VEnv.mk fls₁ []) st3 with
                    | none => (false, st3)
                    | some (vb, st4) =>
                      match foldrSpineMStore (applyM kE ka ℓ fuel) vb sp₁ st4 with
                      | none => (false, st4)
                      | some (w₁', st5) => convM kE ka ℓ fuel depth w₁' w₂ st5
                  | none => convM kE ka ℓ fuel depth w₂ w₁ st3
              | _, _ =>
                let (piOk, st3) := convProofIrrelM ℓ (inferValM kE ka ℓ fuel depth)
                  (whnfM kE ka ℓ fuel true depth) (convM kE ka ℓ fuel depth) w₁ w₂ st2
                if piOk then (true, st3)
                else
                  convWildcardM kE ℓ (evalM kE ka ℓ fuel) (applyM kE ka ℓ fuel)
                    (whnfM kE ka ℓ fuel true depth) (inferValM kE ka ℓ fuel depth)
                    (convM kE ka ℓ fuel depth) w₁ w₂ st3) st

/-- Read back a runtime value `v` to a `KExpr` at binder depth `depth`, threading `Store`. -/
def quoteM (kE : KEnv) (ka : KAccel) (ℓ : Nat) : Nat → Nat → Val → StoreM KExpr
  | 0, _, _, _ => none
  | fuel + 1, depth, v, st =>
    ((match v with
    | .sort fl => pure (.sort fl)
    | .lam dom ρ body => do
      let vd ← evalM kE ka ℓ fuel dom ρ
      let qd ← quoteM kE ka ℓ fuel depth vd
      let vb ← evalM kE ka ℓ fuel body (ρ.push (.neutral (.var depth vd) []))
      let qb ← quoteM kE ka ℓ fuel (depth + 1) vb
      pure (.lam qd qb)
    | .pi dom ρ body => do
      let vd ← evalM kE ka ℓ fuel dom ρ
      let qd ← quoteM kE ka ℓ fuel depth vd
      let vb ← evalM kE ka ℓ fuel body (ρ.push (.neutral (.var depth vd) []))
      let qb ← quoteM kE ka ℓ fuel (depth + 1) vb
      pure (.forallE qd qb)
    | .lamType vd ρ body => do
      let qd ← quoteM kE ka ℓ fuel depth vd
      let vb ← inferOnlyM kE ka ℓ fuel (depth + 1) body (ρ.push (.neutral (.var depth vd) []))
      let qb ← quoteM kE ka ℓ fuel (depth + 1) vb
      pure (.forallE qd qb)
    | .neutral h sp => do
      let qhM : StoreM KExpr :=
        match h with
        | .var lvl _ =>
          if lvl < depth then pure (.bvar (depth - 1 - lvl)) else StoreM.fail
        | .const pos fls => pure (.const pos fls)
        | .ind pos s fls vps vis => do
          let qps ← mapMStore (quoteM kE ka ℓ fuel depth) vps
          let qis ← mapMStore (quoteM kE ka ℓ fuel depth) vis
          pure (.ind pos s fls qps qis)
        | .ctor pos s c fls vps vfds vrec => do
          let qps ← mapMStore (quoteM kE ka ℓ fuel depth) vps
          let qfds ← mapMStore (quoteM kE ka ℓ fuel depth) vfds
          let qrec ← mapMStore (quoteM kE ka ℓ fuel depth) vrec
          pure (.ctor pos s c fls qps qfds qrec)
        | .recr pos sNat fls fl vps vms vmins vis vmaj => do
          let qps ← mapMStore (quoteM kE ka ℓ fuel depth) vps
          let qms ← mapMStore (quoteM kE ka ℓ fuel depth) vms
          let qmins ← mapMStore (quoteM kE ka ℓ fuel depth) vmins
          let qis ← mapMStore (quoteM kE ka ℓ fuel depth) vis
          let qmaj ← quoteM kE ka ℓ fuel depth vmaj
          pure (.recr pos sNat fls fl qps qms qmins qis qmaj)
        | .structProj pos _ f fls vps vmaj =>
          match kE[pos]? with
          | some (.inductive kI) => do
            let qps ← mapMStore (quoteM kE ka ℓ fuel depth) vps
            let qmaj ← quoteM kE ka ℓ fuel depth vmaj
            pure (kQuoteStructProj pos kI fls qps f qmaj)
          | _ => StoreM.fail
        | .quot pos fl vα vr => do
          let qα ← quoteM kE ka ℓ fuel depth vα
          let qr ← quoteM kE ka ℓ fuel depth vr
          pure (.quot pos fl qα qr)
        | .quotMk pos fl vα vr va => do
          let qα ← quoteM kE ka ℓ fuel depth vα
          let qr ← quoteM kE ka ℓ fuel depth vr
          let qa ← quoteM kE ka ℓ fuel depth va
          pure (.quotMk pos fl qα qr qa)
        | .quotLift pos fl₁ fl₂ vα vr vβ vf vh va => do
          let qα ← quoteM kE ka ℓ fuel depth vα
          let qr ← quoteM kE ka ℓ fuel depth vr
          let qβ ← quoteM kE ka ℓ fuel depth vβ
          let qf ← quoteM kE ka ℓ fuel depth vf
          let qh ← quoteM kE ka ℓ fuel depth vh
          let qa ← quoteM kE ka ℓ fuel depth va
          pure (.quotLift pos fl₁ fl₂ qα qr qβ qf qh qa)
        | .quotInd pos fl vα vr vβ vf va => do
          let qα ← quoteM kE ka ℓ fuel depth vα
          let qr ← quoteM kE ka ℓ fuel depth vr
          let qβ ← quoteM kE ka ℓ fuel depth vβ
          let qf ← quoteM kE ka ℓ fuel depth vf
          let qa ← quoteM kE ka ℓ fuel depth va
          pure (.quotInd pos fl qα qr qβ qf qa)
        | .natLit np num => pure (.natLit np num)
        | .strLit spStr str => pure (.strLit spStr str)
        | .proj pu p s fi vmaj => do
          let qmaj ← quoteM kE ka ℓ fuel depth vmaj
          pure (.proj pu p s fi qmaj)
      let qh ← qhM
      foldrSpineMStore (fun acc a => do
        let qa ← quoteM kE ka ℓ fuel depth a
        pure (KExpr.app acc qa)) qh sp) : StoreM KExpr) st

/-- Memoised full type inference of a raw `KExpr` in a certified value environment `ρ`. -/
def inferM (kE : KEnv) (ka : KAccel) (ℓ : Nat) : Nat → Nat → KExpr → VEnv → StoreM Val
  | 0, _, _, _, _ => none
  | fuel + 1, depth, e, ρ, st =>
    withCache (shouldCacheInfer e) (·.inferCache) (fun s m => { s with inferCache := m })
      (depth, e, ρ)
      (match e with
      | .bvar idx => do
        let v ← StoreM.ofOption ρ.values[idx]?
        inferValM kE ka ℓ fuel depth v
      | .sort fl => do
        StoreM.guard (checkLevelValid ρ.levels.size fl)
        let fl' := fl.inst ρ.levels
        pure (.sort fl'.succ)
      | .const pos fls => do
        let (nlevels, ty) ← StoreM.ofOption (getConstType kE pos)
        StoreM.guard (fls.size == nlevels && checkLevelsValid ρ.levels.size fls)
        let ls' := fls.map (·.inst ρ.levels)
        evalM kE ka ℓ fuel ty (VEnv.mk ls' [])
      | .ind pos s fls ps is =>
        match kE[pos]? with
        | some (.inductive kI) => do
          StoreM.guard (fls.size == kI.nlevels && checkLevelsValid ρ.levels.size fls)
          let ls' := fls.map (·.inst ρ.levels)
          let idxTele ← StoreM.ofOption kI.indices[s]?
          let vps ← checkTeleStore (inferM kE ka ℓ fuel depth · ρ) (evalM kE ka ℓ fuel · ρ)
            (evalM kE ka ℓ fuel) (convM kE ka ℓ fuel depth) ls' [] kI.params ps
          let _ ← checkTeleStore (inferM kE ka ℓ fuel depth · ρ) (evalM kE ka ℓ fuel · ρ)
            (evalM kE ka ℓ fuel) (convM kE ka ℓ fuel depth) ls' vps.toList.reverse idxTele is
          pure (.sort (kI.level.inst ls'))
        | _ => StoreM.fail
      | .ctor pos s c fls ps fds recFds =>
        match kE[pos]? with
        | some (.inductive kI) => do
          StoreM.guard (fls.size == kI.nlevels && checkLevelsValid ρ.levels.size fls)
          let ls' := fls.map (·.inst ρ.levels)
          let kc ← StoreM.ofOption (kI.ctors[s]?.bind (·[c]?))
          let vps ← checkTeleStore (inferM kE ka ℓ fuel depth · ρ) (evalM kE ka ℓ fuel · ρ)
            (evalM kE ka ℓ fuel) (convM kE ka ℓ fuel depth) ls' [] kI.params ps
          let vfds ← checkTeleStore (inferM kE ka ℓ fuel depth · ρ) (evalM kE ka ℓ fuel · ρ)
            (evalM kE ka ℓ fuel) (convM kE ka ℓ fuel depth) ls' vps.toList.reverse
            (kc.ordinary.map (·.type)) fds
          StoreM.guard (recFds.size == kc.recursive.size)
          let rfEnv := VEnv.mk ls' (vfds.toList.reverse ++ vps.toList.reverse)
          let _ ← mapMStore (fun idx : Fin kc.recursive.size => do
            let arg ← StoreM.ofOption recFds[idx.val]?
            let tArg ← inferM kE ka ℓ fuel depth arg ρ
            let tExp ← evalM kE ka ℓ fuel (kRecFieldTypeExpr pos kI kc.ordinary.size kc.recursive[idx]) rfEnv
            StoreM.guardConv (convM kE ka ℓ fuel depth tArg tExp)
            pure ()) (Array.ofFn fun idx : Fin kc.recursive.size => idx)
          let vis ← mapMStore (evalM kE ka ℓ fuel · rfEnv) kc.targetIndices
          pure (.neutral (.ind pos s ls' vps vis) [])
        | _ => StoreM.fail
      | .recr pos sNat fls fl ps ms mins is maj =>
        match kE[pos]? with
        | some (.inductive kI) => do
          StoreM.guard (fls.size == kI.nlevels && checkLevelsValid ρ.levels.size fls && checkLevelValid ρ.levels.size fl)
          let ls' := fls.map (·.inst ρ.levels)
          let l' := fl.inst ρ.levels
          StoreM.guard (kI.recAllowed ℓ ls' l')
          let vps ← checkTeleStore (inferM kE ka ℓ fuel depth · ρ) (evalM kE ka ℓ fuel · ρ)
            (evalM kE ka ℓ fuel) (convM kE ka ℓ fuel depth) ls' [] kI.params ps
          StoreM.guard (ms.size == kI.motiveCount)
          let psRev := vps.toList.reverse
          let _ ← mapMStore (fun s₀ : Fin kI.nsorts => do
            let idxTele ← StoreM.ofOption kI.indices[s₀.val]?
            let mExpr ← StoreM.ofOption ms[s₀.val]?
            let tm ← inferM kE ka ℓ fuel depth mExpr ρ
            let exp ← evalM kE ka ℓ fuel
              (kMotiveTypeExpr pos s₀.val kI.nlevels kI.params.size idxTele)
              (VEnv.mk (ls'.push l') psRev)
            StoreM.guardConv (convM kE ka ℓ fuel depth tm exp)
            pure ()) (Array.ofFn fun s₀ : Fin kI.nsorts => s₀)
          let _ ← mapMStore (fun a : Fin kI.nnested => do
            let kaux := kI.auxSorts[a]
            let some (KEntry.inductive kIa) := kE[kaux.containerPos]? | StoreM.fail
            let idxTele ← StoreM.ofOption kIa.indices[kaux.sort]?
            let auxLs := kaux.levels.map (·.inst ls')
            let vauxPs ← mapMStore (evalM kE ka ℓ fuel · (VEnv.mk ls' psRev)) kaux.params
            let mExpr ← StoreM.ofOption ms[kI.nsorts + a.val]?
            let tm ← inferM kE ka ℓ fuel depth mExpr ρ
            let exp ← evalM kE ka ℓ fuel
              (kMotiveTypeExpr kaux.containerPos kaux.sort kIa.nlevels kIa.params.size idxTele)
              (VEnv.mk (auxLs.push l') vauxPs.toList.reverse)
            StoreM.guardConv (convM kE ka ℓ fuel depth tm exp)
            pure ()) (Array.ofFn fun a : Fin kI.nnested => a)
          let vms ← mapMStore (evalM kE ka ℓ fuel · ρ) ms
          StoreM.guard (mins.size == kI.minorCount)
          let caseEnv := VEnv.mk ls' (psRev ++ vms.toList.reverse)
          let _ ← mapMStore (fun s₀ : Fin kI.nsorts => do
            let cs := kI.ctors[s₀]
            let _ ← mapMStore (fun c : Fin cs.size => do
              let minExpr ← StoreM.ofOption mins[kI.minorIdx (.inl s₀.val) c.val]?
              let tmin ← inferM kE ka ℓ fuel depth minExpr ρ
              let exp ← evalM kE ka ℓ fuel (kPrimaryCaseFnTypeExpr pos s₀.val c.val kI) caseEnv
              StoreM.guardConv (convM kE ka ℓ fuel depth tmin exp)
              pure ()) (Array.ofFn fun c : Fin cs.size => c)
            pure ()) (Array.ofFn fun s₀ : Fin kI.nsorts => s₀)
          let _ ← mapMStore (fun a : Fin kI.nnested => do
            let kaux := kI.auxSorts[a]
            let _ ← mapMStore (fun c : Fin kaux.ctors.size => do
              let minExpr ← StoreM.ofOption mins[kI.minorIdx (.inr a.val) c.val]?
              let tmin ← inferM kE ka ℓ fuel depth minExpr ρ
              let exp ← evalM kE ka ℓ fuel (kAuxCaseFnTypeExpr kE pos a.val c.val kI) caseEnv
              StoreM.guardConv (convM kE ka ℓ fuel depth tmin exp)
              pure ()) (Array.ofFn fun c : Fin kaux.ctors.size => c)
            pure ()) (Array.ofFn fun a : Fin kI.nnested => a)
          let targetM : StoreM (Array Val × Val) :=
            match sNat with
            | .inl s₀ => do
              let idxTele ← StoreM.ofOption kI.indices[s₀]?
              let vis ← checkTeleStore (inferM kE ka ℓ fuel depth · ρ) (evalM kE ka ℓ fuel · ρ)
                (evalM kE ka ℓ fuel) (convM kE ka ℓ fuel depth) ls' psRev idxTele is
              pure (vis, Val.neutral (.ind pos s₀ ls' vps vis) [])
            | .inr a => do
              let kaux ← StoreM.ofOption kI.auxSorts[a]?
              let some (KEntry.inductive kIa) := kE[kaux.containerPos]? | StoreM.fail
              let idxTele ← StoreM.ofOption kIa.indices[kaux.sort]?
              let auxLs := kaux.levels.map (·.inst ls')
              let vauxPs ← mapMStore (evalM kE ka ℓ fuel · (VEnv.mk ls' psRev)) kaux.params
              let vis ← checkTeleStore (inferM kE ka ℓ fuel depth · ρ) (evalM kE ka ℓ fuel · ρ)
                (evalM kE ka ℓ fuel) (convM kE ka ℓ fuel depth) auxLs vauxPs.toList.reverse idxTele is
              pure (vis, Val.neutral (.ind kaux.containerPos kaux.sort auxLs vauxPs vis) [])
          let (vis, expectedMajTy) ← targetM
          let tmaj ← inferM kE ka ℓ fuel depth maj ρ
          StoreM.guardConv (convM kE ka ℓ fuel depth tmaj expectedMajTy)
          let vmaj ← evalM kE ka ℓ fuel maj ρ
          let motive ← StoreM.ofOption vms[kI.motiveIdx sNat]?
          let r1 ← foldlMStore (applyM kE ka ℓ fuel) motive vis
          applyM kE ka ℓ fuel r1 vmaj
        | _ => StoreM.fail
      | .quot pos fl α r =>
        match kE[pos]? with
        | some (.quot _) => do
          StoreM.guard (checkLevelValid ρ.levels.size fl)
          let l' := fl.inst ρ.levels
          let tα ← inferM kE ka ℓ fuel depth α ρ
          StoreM.guardConv (convM kE ka ℓ fuel depth tα (.sort l'))
          let vα ← evalM kE ka ℓ fuel α ρ
          let tr ← inferM kE ka ℓ fuel depth r ρ
          let relTy ← evalM kE ka ℓ fuel kQuotRelTypeExpr (VEnv.mk #[l'] [vα])
          StoreM.guardConv (convM kE ka ℓ fuel depth tr relTy)
          pure (.sort l')
        | _ => StoreM.fail
      | .quotMk pos fl α r a =>
        match kE[pos]? with
        | some (.quot _) => do
          StoreM.guard (checkLevelValid ρ.levels.size fl)
          let l' := fl.inst ρ.levels
          let tα ← inferM kE ka ℓ fuel depth α ρ
          StoreM.guardConv (convM kE ka ℓ fuel depth tα (.sort l'))
          let vα ← evalM kE ka ℓ fuel α ρ
          let tr ← inferM kE ka ℓ fuel depth r ρ
          let relTy ← evalM kE ka ℓ fuel kQuotRelTypeExpr (VEnv.mk #[l'] [vα])
          StoreM.guardConv (convM kE ka ℓ fuel depth tr relTy)
          let vr ← evalM kE ka ℓ fuel r ρ
          let ta ← inferM kE ka ℓ fuel depth a ρ
          StoreM.guardConv (convM kE ka ℓ fuel depth ta vα)
          pure (.neutral (.quot pos l' vα vr) [])
        | _ => StoreM.fail
      | .quotLift pos fl₁ fl₂ α r β f h a =>
        match kE[pos]? with
        | some (.quot eqPos) => do
          StoreM.guard (checkLevelValid ρ.levels.size fl₁ && checkLevelValid ρ.levels.size fl₂)
          let l₁' := fl₁.inst ρ.levels
          let l₂' := fl₂.inst ρ.levels
          let tα ← inferM kE ka ℓ fuel depth α ρ
          StoreM.guardConv (convM kE ka ℓ fuel depth tα (.sort l₁'))
          let vα ← evalM kE ka ℓ fuel α ρ
          let tr ← inferM kE ka ℓ fuel depth r ρ
          let relTy ← evalM kE ka ℓ fuel kQuotRelTypeExpr (VEnv.mk #[l₁'] [vα])
          StoreM.guardConv (convM kE ka ℓ fuel depth tr relTy)
          let vr ← evalM kE ka ℓ fuel r ρ
          let tβ ← inferM kE ka ℓ fuel depth β ρ
          StoreM.guardConv (convM kE ka ℓ fuel depth tβ (.sort l₂'))
          let vβ ← evalM kE ka ℓ fuel β ρ
          let tf ← inferM kE ka ℓ fuel depth f ρ
          let arrTy ← evalM kE ka ℓ fuel kArrowExpr (VEnv.mk #[] [vβ, vα])
          StoreM.guardConv (convM kE ka ℓ fuel depth tf arrTy)
          let vf ← evalM kE ka ℓ fuel f ρ
          let th ← inferM kE ka ℓ fuel depth h ρ
          let compatTy ← evalM kE ka ℓ fuel (kQuotCompatTypeExpr eqPos)
            (VEnv.mk #[l₁', l₂'] [vf, vβ, vr, vα])
          StoreM.guardConv (convM kE ka ℓ fuel depth th compatTy)
          let ta ← inferM kE ka ℓ fuel depth a ρ
          StoreM.guardConv (convM kE ka ℓ fuel depth ta (.neutral (.quot pos l₁' vα vr) []))
          pure vβ
        | _ => StoreM.fail
      | .quotInd pos fl α r β f a =>
        match kE[pos]? with
        | some (.quot _) => do
          StoreM.guard (checkLevelValid ρ.levels.size fl)
          let l' := fl.inst ρ.levels
          let tα ← inferM kE ka ℓ fuel depth α ρ
          StoreM.guardConv (convM kE ka ℓ fuel depth tα (.sort l'))
          let vα ← evalM kE ka ℓ fuel α ρ
          let tr ← inferM kE ka ℓ fuel depth r ρ
          let relTy ← evalM kE ka ℓ fuel kQuotRelTypeExpr (VEnv.mk #[l'] [vα])
          StoreM.guardConv (convM kE ka ℓ fuel depth tr relTy)
          let vr ← evalM kE ka ℓ fuel r ρ
          let tβ ← inferM kE ka ℓ fuel depth β ρ
          let motTy ← evalM kE ka ℓ fuel (kQuotMotiveTypeExpr pos) (VEnv.mk #[l'] [vr, vα])
          StoreM.guardConv (convM kE ka ℓ fuel depth tβ motTy)
          let vβ ← evalM kE ka ℓ fuel β ρ
          let tf ← inferM kE ka ℓ fuel depth f ρ
          let minTy ← evalM kE ka ℓ fuel (kQuotMinorTypeExpr pos) (VEnv.mk #[l'] [vβ, vr, vα])
          StoreM.guardConv (convM kE ka ℓ fuel depth tf minTy)
          let ta ← inferM kE ka ℓ fuel depth a ρ
          StoreM.guardConv (convM kE ka ℓ fuel depth ta (.neutral (.quot pos l' vα vr) []))
          let va ← evalM kE ka ℓ fuel a ρ
          applyM kE ka ℓ fuel vβ va
        | _ => StoreM.fail
      | .natLit np _ => do
        StoreM.guard (ka.natPos? == some np)
        pure (.neutral (.ind np 0 #[] #[] #[]) [])
      | .strLit spStr _ =>
        match ka.strPos? with
        | some sa => do
          StoreM.guard (sa.pos == spStr)
          evalM kE ka ℓ fuel sa.stringType (VEnv.mk #[] [])
        | none => StoreM.fail
      | .proj pu p s fi e => do
        StoreM.guard (ka.punitPos? == some pu)
        let tmaj ← inferM kE ka ℓ fuel depth e ρ
        let wtmaj ← whnfM kE ka ℓ fuel true depth tmaj
        match wtmaj with
        | .neutral (.ind p' s' fls vps vis) [] =>
          StoreM.guard (p' == p && s' == s && vis.isEmpty)
          let some (.inductive kI) := kE[p]? | StoreM.fail
          let some cs := kI.ctors[s]? | StoreM.fail
          StoreM.guard (cs.size == 1)
          let some idxTele := kI.indices[s]? | StoreM.fail
          StoreM.guard idxTele.isEmpty
          let kc := cs[0]!
          let some mb := kProjMotiveBody pu p s kI kc fls fi | StoreM.fail
          StoreM.guard (checkGenericProj kE ka ℓ fuel pu p s kI kc fls fi)
          let vmaj ← evalM kE ka ℓ fuel e ρ
          evalM kE ka ℓ fuel mb (VEnv.mk (FLevel.params ℓ) (vmaj :: vps.toList.reverse))
        | _ => StoreM.fail
      | .app f a => do
        let tf ← inferM kE ka ℓ fuel depth f ρ
        let ta ← inferM kE ka ℓ fuel depth a ρ
        match tf with
        | .lamType vd ρ' body' => do
          StoreM.guardConv (convM kE ka ℓ fuel depth ta vd)
          let va ← evalM kE ka ℓ fuel a ρ
          inferOnlyM kE ka ℓ fuel depth body' (ρ'.push va)
        | _ => do
          let wtf ← whnfM kE ka ℓ fuel true depth tf
          match wtf with
          | .pi dom ρ' body' => do
            let vd ← evalM kE ka ℓ fuel dom ρ'
            StoreM.guardConv (convM kE ka ℓ fuel depth ta vd)
            let va ← evalM kE ka ℓ fuel a ρ
            evalM kE ka ℓ fuel body' (ρ'.push va)
          | .lamType vd ρ' body' => do
            StoreM.guardConv (convM kE ka ℓ fuel depth ta vd)
            let va ← evalM kE ka ℓ fuel a ρ
            inferOnlyM kE ka ℓ fuel depth body' (ρ'.push va)
          | _ => StoreM.fail
      | .lam dom body => do
        let td ← inferM kE ka ℓ fuel depth dom ρ
        let wtd ← whnfM kE ka ℓ fuel true depth td
        match wtd with
        | .sort _ => do
          let vd ← evalM kE ka ℓ fuel dom ρ
          let _ ← inferM kE ka ℓ fuel (depth + 1) body (ρ.push (.neutral (.var depth vd) []))
          pure (.lamType vd ρ body)
        | _ => StoreM.fail
      | .forallE dom body => do
        let td ← inferM kE ka ℓ fuel depth dom ρ
        let wtd ← whnfM kE ka ℓ fuel true depth td
        match wtd with
        | .sort u => do
          let vd ← evalM kE ka ℓ fuel dom ρ
          let tb ← inferM kE ka ℓ fuel (depth + 1) body (ρ.push (.neutral (.var depth vd) []))
          let wtb ← whnfM kE ka ℓ fuel true (depth + 1) tb
          match wtb with
          | .sort w => pure (.sort (u.imax w))
          | _ => StoreM.fail
        | _ => StoreM.fail
      | .letE ty val body => do
        let tty ← inferM kE ka ℓ fuel depth ty ρ
        let wtty ← whnfM kE ka ℓ fuel true depth tty
        match wtty with
        | .sort _ => do
          let vty ← evalM kE ka ℓ fuel ty ρ
          let tval ← inferM kE ka ℓ fuel depth val ρ
          StoreM.guardConv (convM kE ka ℓ fuel depth tval vty)
          let vval ← evalM kE ka ℓ fuel val ρ
          inferM kE ka ℓ fuel depth body (ρ.push vval)
        | _ => StoreM.fail) st

/-- Verify `GenericProjOK` for field `fi` of unindexed single-constructor `(p, s, 0)` at `fls`.
Uses the O(f) `of_allRecAllowed` fast path whenever all ordinary fields `0..f` satisfy `recAllowed`,
and otherwise checks mentioned earlier fields recursively and checks `kProjMotiveBody` in the
generic parameter context `Γ₁` with a fresh `Store.empty`. -/
def checkGenericProj (kE : KEnv) (ka : KAccel) (ℓ : Nat) :
    Nat → Nat → Nat → Nat → KInductive → KCtor → Array FLevel → Sum Nat Nat → Bool
  | 0, _, _, _, _, _, _, _ => false
  | fuel + 1, pu, p, s, kI, kc, fls, fi =>
    let fastOk :=
      match fi with
      | .inl f =>
        if f < kc.ordinary.size then
          (List.range (f + 1)).all fun j =>
            match kc.ordinary[j]? with
            | some fd => kI.recAllowed ℓ fls (fd.level.inst fls)
            | none => false
        else false
      | .inr _ => false
    if fastOk then true
    else
      let baseInfo? : Option (KExpr × Nat × Option FLevel) :=
        match fi with
        | .inl f => kc.ordinary[f]?.map fun fd => (fd.type, f, some (fd.level.inst fls))
        | .inr r => kc.recursive[r]?.map fun krf =>
            (kRecFieldTypeExpr p kI kc.ordinary.size krf, kc.ordinary.size, none)
      match baseInfo? with
      | none => false
      | some (baseTy, nf, flExp?) =>
        if !baseTy.noProj then false
        else
          match kProjMotiveBody pu p s kI kc fls fi with
          | none => false
          | some mb =>
            let earlierOk := (List.range nf).all fun j =>
              if baseTy.mentions (nf - 1 - j) then
                checkGenericProj kE ka ℓ fuel pu p s kI kc fls (.inl j)
              else true
            if !earlierOk then false
            else
              match buildGenericParamsM (evalM kE ka ℓ fuel) fls kI.params Store.empty with
              | none => false
              | some (pAcc, st1) =>
                let np := kI.params.size
                if hlen : pAcc.length = np then
                  let vpsGen := Array.ofFn fun idx : Fin np => pAcc[np - 1 - idx.val]'(by omega)
                  let vmajGen := Val.neutral (.var np (.neutral (.ind p s fls vpsGen #[]) [])) []
                  let ρGen := VEnv.mk (FLevel.params ℓ) (vmajGen :: pAcc)
                  match inferM kE ka ℓ fuel (np + 1) mb ρGen st1 with
                  | none => false
                  | some (tmb, st2) =>
                    match whnfM kE ka ℓ fuel true (np + 1) tmb st2 with
                    | some (.sort v, _) =>
                      kI.recAllowed ℓ fls v &&
                        (match flExp? with | some flExp => kLevelEq ℓ v flExp | none => true)
                    | _ => false
                else false

end

/-! ### Type conversion and pure entry points (starting from `Store.empty`) -/

/-- Memoised type conversion wrapper (`TypeEqSpec`). Directly delegates to strong `convM`. -/
def convTypesM (kE : KEnv) (ka : KAccel) (ℓ fuel depth : Nat) (v₁ v₂ : Val) (st : Store) : Bool × Store :=
  convM kE ka ℓ fuel depth v₁ v₂ st

/-- Pure `eval` starting from `Store.empty`. -/
def eval (kE : KEnv) (ℓ fuel : Nat) (e : KExpr) (ρ : VEnv) (ka : KAccel := {}) : Option Val :=
  (evalM kE ka ℓ fuel e ρ Store.empty).map Prod.fst

/-- Pure `apply` starting from `Store.empty`. -/
def apply (kE : KEnv) (ℓ fuel : Nat) (vf va : Val) (ka : KAccel := {}) : Option Val :=
  (applyM kE ka ℓ fuel vf va Store.empty).map Prod.fst

/-- Pure `whnf` starting from `Store.empty`. -/
def whnf (kE : KEnv) (ℓ fuel : Nat) (unfoldDelta : Bool) (depth : Nat) (v : Val) (ka : KAccel := {}) : Option Val :=
  (whnfM kE ka ℓ fuel unfoldDelta depth v Store.empty).map Prod.fst

/-- Pure `inferVal` starting from `Store.empty`. -/
def inferVal (kE : KEnv) (ℓ fuel depth : Nat) (v : Val) (ka : KAccel := {}) : Option Val :=
  (inferValM kE ka ℓ fuel depth v Store.empty).map Prod.fst

/-- Pure `inferOnly` starting from `Store.empty`. -/
def inferOnly (kE : KEnv) (ℓ fuel depth : Nat) (e : KExpr) (ρ : VEnv) (ka : KAccel := {}) : Option Val :=
  (inferOnlyM kE ka ℓ fuel depth e ρ Store.empty).map Prod.fst

/-- Pure `conv` starting from `Store.empty`. -/
def conv (kE : KEnv) (ℓ fuel depth : Nat) (v₁ v₂ : Val) (ka : KAccel := {}) : Bool :=
  (convM kE ka ℓ fuel depth v₁ v₂ Store.empty).1

/-- Pure `convTypes` starting from `Store.empty`. -/
def convTypes (kE : KEnv) (ℓ fuel depth : Nat) (v₁ v₂ : Val) (ka : KAccel := {}) : Bool :=
  (convTypesM kE ka ℓ fuel depth v₁ v₂ Store.empty).1

/-- Pure `quote` starting from `Store.empty`. -/
def quote (kE : KEnv) (ℓ fuel depth : Nat) (v : Val) (ka : KAccel := {}) : Option KExpr :=
  (quoteM kE ka ℓ fuel depth v Store.empty).map Prod.fst

/-- Pure `infer` starting from `Store.empty`. -/
def infer (kE : KEnv) (ℓ fuel depth : Nat) (e : KExpr) (ρ : VEnv) (ka : KAccel := {}) : Option Val :=
  (inferM kE ka ℓ fuel depth e ρ Store.empty).map Prod.fst

end Metalean.Checker.Value
