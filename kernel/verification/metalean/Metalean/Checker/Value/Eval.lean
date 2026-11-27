/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Helpers

@[expose] public section

namespace Metalean.Checker.Value

open Metalean.Checker.Fast (FLevel)

/-! ### Higher-order collection helpers (outside the fuel mutual block) -/

/-- Apply a monadic binary function to a snoc-ordered spine (oldest/rightmost element first). -/
def foldrSpineM {α β : Type} (f : α → β → Option α) (init : α) : List β → Option α
  | [] => some init
  | a :: sp => do
    let acc ← foldrSpineM f init sp
    f acc a

/-- Pairwise boolean predicate on two arrays of equal length. -/
def all2Arr {α : Type} (p : α → α → Bool) (xs ys : Array α) : Bool :=
  if _ : xs.size = ys.size then
    (List.range xs.size).all fun i =>
      match xs[i]?, ys[i]? with
      | some x, some y => p x y
      | _, _ => false
  else false

/-- Pairwise boolean predicate on two lists of equal length. -/
def all2List {α : Type} (p : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => p x y && all2List p xs ys
  | _, _ => false

/-- Check an array of arguments against a dependent telescope `tele`, returning evaluated values. -/
def checkTeleM (inferFn : KExpr → Option Val) (evalFn : KExpr → Option Val)
    (evalInFn : KExpr → VEnv → Option Val) (convFn : Val → Val → Bool)
    (ls : Array FLevel) (initVals : List Val)
    (tele args : Array KExpr) : Option (Array Val) :=
  if h : tele.size = args.size then
    let rec go (i : Nat) (vals : List Val) (acc : Array Val) : Option (Array Val) :=
      if hi : i < tele.size then do
        let arg := args[i]'(by omega)
        let tArg ← inferFn arg
        let tExp ← evalInFn tele[i] (VEnv.mk ls vals)
        guard (convFn tArg tExp)
        let vArg ← evalFn arg
        go (i + 1) (vArg :: vals) (acc.push vArg)
      else some acc
    termination_by tele.size - i
    go 0 initVals (Array.mkEmpty tele.size)
  else none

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
  | some (.opaque nlevels ty) => some (nlevels, ty)
  | some (.def nlevels ty _ _) => some (nlevels, ty)
  | _ => none

/-! ### Core pure fuel-indexed value-based kernel (`eval`, `apply`, `whnf`, `inferVal`, `inferOnly`, `conv`, `quote`, `infer`) -/

mutual

/-- Evaluate a `KExpr` in a value environment `ρ` (Algorithmic twin of `nbe.rs::eval`). -/
def eval (kE : KEnv) (ℓ : Nat) : Nat → KExpr → VEnv → Option Val
  | 0, _, _ => none
  | fuel + 1, e, ρ =>
    match e with
    | .bvar idx => ρ.values[idx]?
    | .sort fl => some (.sort (fl.inst ρ.levels))
    | .const pos fls => some (.neutral (.const pos (fls.map (·.inst ρ.levels))) [])
    | .ind pos s fls ps is => do
      let vps ← ps.mapM (eval kE ℓ fuel · ρ)
      let vis ← is.mapM (eval kE ℓ fuel · ρ)
      some (.neutral (.ind pos s (fls.map (·.inst ρ.levels)) vps vis) [])
    | .ctor pos s c fls ps fds recFds => do
      let vps ← ps.mapM (eval kE ℓ fuel · ρ)
      let vfds ← fds.mapM (eval kE ℓ fuel · ρ)
      let vrec ← recFds.mapM (eval kE ℓ fuel · ρ)
      some (.neutral (.ctor pos s c (fls.map (·.inst ρ.levels)) vps vfds vrec) [])
    | .recr pos s fls fl ps ms mins is maj => do
      let vps ← ps.mapM (eval kE ℓ fuel · ρ)
      let vms ← ms.mapM (eval kE ℓ fuel · ρ)
      let vmins ← mins.mapM (eval kE ℓ fuel · ρ)
      let vis ← is.mapM (eval kE ℓ fuel · ρ)
      let vmaj ← eval kE ℓ fuel maj ρ
      some (.neutral (.recr pos s (fls.map (·.inst ρ.levels)) (fl.inst ρ.levels)
        vps vms vmins vis vmaj) [])
    | .quot pos fl α r => do
      let vα ← eval kE ℓ fuel α ρ
      let vr ← eval kE ℓ fuel r ρ
      some (.neutral (.quot pos (fl.inst ρ.levels) vα vr) [])
    | .quotMk pos fl α r a => do
      let vα ← eval kE ℓ fuel α ρ
      let vr ← eval kE ℓ fuel r ρ
      let va ← eval kE ℓ fuel a ρ
      some (.neutral (.quotMk pos (fl.inst ρ.levels) vα vr va) [])
    | .quotLift pos fl₁ fl₂ α r β f h a => do
      let vα ← eval kE ℓ fuel α ρ
      let vr ← eval kE ℓ fuel r ρ
      let vβ ← eval kE ℓ fuel β ρ
      let vf ← eval kE ℓ fuel f ρ
      let vh ← eval kE ℓ fuel h ρ
      let va ← eval kE ℓ fuel a ρ
      some (.neutral (.quotLift pos (fl₁.inst ρ.levels) (fl₂.inst ρ.levels)
        vα vr vβ vf vh va) [])
    | .quotInd pos fl α r β f a => do
      let vα ← eval kE ℓ fuel α ρ
      let vr ← eval kE ℓ fuel r ρ
      let vβ ← eval kE ℓ fuel β ρ
      let vf ← eval kE ℓ fuel f ρ
      let va ← eval kE ℓ fuel a ρ
      some (.neutral (.quotInd pos (fl.inst ρ.levels) vα vr vβ vf va) [])
    | .app f a => do
      let vf ← eval kE ℓ fuel f ρ
      let va ← eval kE ℓ fuel a ρ
      apply kE ℓ fuel vf va
    | .lam dom body => some (.lam dom ρ body)
    | .forallE dom body => some (.pi dom ρ body)
    | .letE _ val body => do
      let vv ← eval kE ℓ fuel val ρ
      eval kE ℓ fuel body (ρ.push vv)

/-- Apply a value `vf` to an argument value `va` (β-reducing `.lam` immediately). -/
def apply (kE : KEnv) (ℓ : Nat) : Nat → Val → Val → Option Val
  | 0, _, _ => none
  | fuel + 1, vf, va =>
    match vf with
    | .lam _ ρ body => eval kE ℓ fuel body (ρ.push va)
    | .neutral h sp => some (.neutral h (va :: sp))
    | _ => none

/-- Weak-head normal form on values.
- `unfoldDelta = true`: unfolds transparent definitions.
- `unfoldDelta = false`: stops at transparent definitions for lazy delta conversion.
Implements δ, `structProj` ι (no Prop recheck: removable #7), quotient ι (no major fitting: removable #6),
primary/auxiliary ι (no major fitting: removable #5), primary/auxiliary structure η (no major recheck:
removable #10; Corollary 2.10), and K-like reduction (Theorem 2.9). -/
def whnf (kE : KEnv) (ℓ : Nat) : Nat → Bool → Nat → Val → Option Val
  | 0, _, _, _ => none
  | fuel + 1, unfoldDelta, depth, v =>
    match v with
    | .neutral h sp =>
      match h with
      | .const pos fls =>
        if unfoldDelta then
          match kE[pos]? with
          | some (.def _ _ val _) => do
            let vb ← eval kE ℓ fuel val (VEnv.mk fls [])
            let v' ← foldrSpineM (apply kE ℓ fuel) vb sp
            whnf kE ℓ fuel unfoldDelta depth v'
          | _ => some v
        else some v
      | .structProj pos s f fls vps vmaj => do
        let maj' ← whnf kE ℓ fuel true depth vmaj
        match maj' with
        | .neutral (.ctor pos' s' c' _ _ vfds _) [] =>
          if pos' == pos && s' == s && c' == 0 then
            match vfds[f]? with
            | some vf => do
              let v' ← foldrSpineM (apply kE ℓ fuel) vf sp
              whnf kE ℓ fuel unfoldDelta depth v'
            | none => some v
          else some v
        | _ => some v
      | .quotLift pos _ _ _ _ _ vf _ va => do
        let qa' ← whnf kE ℓ fuel true depth va
        match qa' with
        | .neutral (.quotMk pos' _ _ _ a) [] =>
          if pos' == pos then do
            let vr ← apply kE ℓ fuel vf a
            let v' ← foldrSpineM (apply kE ℓ fuel) vr sp
            whnf kE ℓ fuel unfoldDelta depth v'
          else some v
        | _ => some v
      | .quotInd pos _ _ _ _ vf va => do
        let qa' ← whnf kE ℓ fuel true depth va
        match qa' with
        | .neutral (.quotMk pos' _ _ _ a) [] =>
          if pos' == pos then do
            let vr ← apply kE ℓ fuel vf a
            let v' ← foldrSpineM (apply kE ℓ fuel) vr sp
            whnf kE ℓ fuel unfoldDelta depth v'
          else some v
        | _ => some v
      | .recr pos sNat fls fl vps vms vmins vis vmaj =>
        match kE[pos]? with
        | some (.inductive kI) =>
          match sNat with
          | .inl s₀ =>
            -- 1. K-like reduction (Theorem 2.9, primary sort in Prop with 1 0-field ctor)
            let tryKLike : Option (Option Val) := do
              let ctors ← kI.ctors[s₀]?
              if ctors.size == 1 then
                let kc := ctors[0]!
                if kc.ordinary.isEmpty && kc.recursive.isEmpty &&
                    kLevelEq ℓ (kI.level.inst fls) .zero then
                  let ctorIs ← kc.targetIndices.mapM (eval kE ℓ fuel · (VEnv.mk fls vps.toList.reverse))
                  if all2Arr (conv kE ℓ fuel depth) vis ctorIs then
                    match vmins[kI.minorIdx (.inl s₀) 0]? with
                    | some vmin => some (do
                        let v' ← foldrSpineM (apply kE ℓ fuel) vmin sp
                        whnf kE ℓ fuel unfoldDelta depth v')
                    | none => some none
                  else some none
                else some none
              else some none
            match tryKLike with
            | some (some res) => res
            | _ => do
              let maj' ← whnf kE ℓ fuel true depth vmaj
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
                      let ihs ← (Array.ofFn fun idx : Fin kc.recursive.size => idx).mapM fun idx => do
                        let krf := kc.recursive[idx]
                        let r := vrec[idx.val]!
                        if krf.tele.isEmpty then
                          let ihIs ← krf.indices.mapM
                            (eval kE ℓ fuel · (VEnv.mk fls (fdsRev ++ psRev)))
                          some (.neutral (.recr pos krf.target fls fl vps vms vmins ihIs r) [])
                        else
                          let ihExpr := mkRecIHExpr pos kI.nlevels kI.params.size
                            vms.size vmins.size vfds.size krf.target krf.tele krf.indices
                          let ihEnv := VEnv.mk (fls.push fl)
                            (fdsRev ++ psRev ++ [r] ++ minsRev ++ msRev)
                          eval kE ℓ fuel ihExpr ihEnv
                      let r1 ← vfds.foldlM (apply kE ℓ fuel) vmin
                      let r2 ← vrec.foldlM (apply kE ℓ fuel) r1
                      let r3 ← ihs.foldlM (apply kE ℓ fuel) r2
                      let v' ← foldrSpineM (apply kE ℓ fuel) r3 sp
                      whnf kE ℓ fuel unfoldDelta depth v'
                    else some v
                  | _, _ => some v
                else some v
              | _ =>
                -- Primary structure η (no major recheck: removable #10)
                if kI.isStructure && s₀ == 0 then
                  match kI.ctors[0]?.bind (·[0]?), vmins[0]? with
                  | some kc, some vmin => do
                    let projs := Array.ofFn fun f : Fin kc.ordinary.size =>
                      Val.neutral (.structProj pos 0 f.val fls vps maj') []
                    let r1 ← projs.foldlM (apply kE ℓ fuel) vmin
                    let v' ← foldrSpineM (apply kE ℓ fuel) r1 sp
                    whnf kE ℓ fuel unfoldDelta depth v'
                  | _, _ => some v
                else some v
          | .inr a =>
            match kI.auxSorts[a]? with
            | some kaux =>
              match kE[kaux.containerPos]? with
              | some (.inductive kIa) =>
                -- 1. Auxiliary K-like reduction (Theorem 2.9, auxiliary sort in Prop)
                let tryAuxKLike : Option (Option Val) := do
                  let ctors ← kIa.ctors[kaux.sort]?
                  if ctors.size == 1 then
                    let kcA := ctors[0]!
                    let kac ← kaux.ctors[0]?
                    let auxLs := kaux.levels.map (·.inst fls)
                    if kcA.ordinary.isEmpty && kcA.recursive.isEmpty && kac.ihFieldPos.isEmpty &&
                        kLevelEq ℓ (kIa.level.inst auxLs) .zero then
                      let vauxPs ← kaux.params.mapM
                        (eval kE ℓ fuel · (VEnv.mk fls vps.toList.reverse))
                      let ctorIs ← kcA.targetIndices.mapM
                        (eval kE ℓ fuel · (VEnv.mk auxLs vauxPs.toList.reverse))
                      if all2Arr (conv kE ℓ fuel depth) vis ctorIs then
                        match vmins[kI.minorIdx (.inr a) 0]? with
                        | some vmin => some (do
                            let v' ← foldrSpineM (apply kE ℓ fuel) vmin sp
                            whnf kE ℓ fuel unfoldDelta depth v')
                        | none => some none
                      else some none
                    else some none
                  else some none
                match tryAuxKLike with
                | some (some res) => res
                | _ => do
                  let maj' ← whnf kE ℓ fuel true depth vmaj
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
                          let ihs ← (Array.ofFn fun idx : Fin kac.ihFieldPos.size => idx).mapM fun idx => do
                            let fp := kac.ihFieldPos[idx]
                            let target ← kac.ihTarget[idx.val]?
                            let tele ← kac.ihTele[idx.val]?
                            let idxs ← kac.ihIndices[idx.val]?
                            let r ← if fp < vfds.size then vfds[fp]? else vrec[fp - vfds.size]?
                            if tele.isEmpty then
                              let ihIs ← idxs.mapM
                                (eval kE ℓ fuel · (VEnv.mk fls (recRev ++ fdsRev ++ psRev)))
                              some (.neutral (.recr pos target fls fl vps vms vmins ihIs r) [])
                            else
                              let ihExpr := mkRecIHExpr pos kI.nlevels kI.params.size
                                vms.size vmins.size (vfds.size + vrec.size) target tele idxs
                              let ihEnv := VEnv.mk (fls.push fl)
                                (recRev ++ fdsRev ++ psRev ++ [r] ++ minsRev ++ msRev)
                              eval kE ℓ fuel ihExpr ihEnv
                          let r1 ← vfds.foldlM (apply kE ℓ fuel) vmin
                          let r2 ← vrec.foldlM (apply kE ℓ fuel) r1
                          let r3 ← ihs.foldlM (apply kE ℓ fuel) r2
                          let v' ← foldrSpineM (apply kE ℓ fuel) r3 sp
                          whnf kE ℓ fuel unfoldDelta depth v'
                        else some v
                      | _, _ => some v
                    else some v
                  | _ =>
                    -- Auxiliary structure η (Corollary 2.10, `WHRed.structAuxIota_defeq`)
                    if kIa.isStructure && kaux.sort == 0 then
                      match kIa.ctors[0]?.bind (·[0]?), kaux.ctors[0]?, vmins[kI.minorIdx (.inr a) 0]? with
                      | some kcA, some kac, some vmin =>
                        if kcA.ordinary.size == kac.ctorNfields && kac.ctorNrecFields == 0 then do
                          let auxLs := kaux.levels.map (·.inst fls)
                          let vauxPs ← kaux.params.mapM
                            (eval kE ℓ fuel · (VEnv.mk fls vps.toList.reverse))
                          let projs := Array.ofFn fun f : Fin kcA.ordinary.size =>
                            Val.neutral (.structProj kaux.containerPos 0 f.val auxLs vauxPs maj') []
                          let psRev := vps.toList.reverse
                          let fdsRev := projs.toList.reverse
                          let msRev := vms.toList.reverse
                          let minsRev := vmins.toList.reverse
                          let ihs ← (Array.ofFn fun idx : Fin kac.ihFieldPos.size => idx).mapM fun idx => do
                            let fp := kac.ihFieldPos[idx]
                            let target ← kac.ihTarget[idx.val]?
                            let tele ← kac.ihTele[idx.val]?
                            let idxs ← kac.ihIndices[idx.val]?
                            let r ← projs[fp]?
                            if tele.isEmpty then
                              let ihIs ← idxs.mapM
                                (eval kE ℓ fuel · (VEnv.mk fls (fdsRev ++ psRev)))
                              some (.neutral (.recr pos target fls fl vps vms vmins ihIs r) [])
                            else
                              let ihExpr := mkRecIHExpr pos kI.nlevels kI.params.size
                                vms.size vmins.size projs.size target tele idxs
                              let ihEnv := VEnv.mk (fls.push fl)
                                (fdsRev ++ psRev ++ [r] ++ minsRev ++ msRev)
                              eval kE ℓ fuel ihExpr ihEnv
                          let r1 ← projs.foldlM (apply kE ℓ fuel) vmin
                          let r2 ← ihs.foldlM (apply kE ℓ fuel) r1
                          let v' ← foldrSpineM (apply kE ℓ fuel) r2 sp
                          whnf kE ℓ fuel unfoldDelta depth v'
                        else some v
                      | _, _, _ => some v
                    else some v
              | _ => some v
            | none => some v
        | _ => some v
      | _ => some v
    | _ => some v

/-- Conditional infer-only on a runtime value `v` (assumes `v`'s representative is well-typed). -/
def inferVal (kE : KEnv) (ℓ : Nat) : Nat → Nat → Val → Option Val
  | 0, _, _ => none
  | fuel + 1, depth, v =>
    match v with
    | .sort fl => some (.sort fl.succ)
    | .lam dom ρ body => do
      let vd ← eval kE ℓ fuel dom ρ
      some (.lamType vd ρ body)
    | .pi dom ρ body => do
      let td ← inferOnly kE ℓ fuel depth dom ρ
      let .sort u ← whnf kE ℓ fuel true depth td | none
      let vd ← eval kE ℓ fuel dom ρ
      let tb ← inferOnly kE ℓ fuel (depth + 1) body (ρ.push (.neutral (.var depth vd) []))
      let .sort w ← whnf kE ℓ fuel true (depth + 1) tb | none
      some (.sort (u.imax w))
    | .lamType vd ρ body => do
      let td ← inferVal kE ℓ fuel depth vd
      let .sort u ← whnf kE ℓ fuel true depth td | none
      let tbt ← inferOnly kE ℓ fuel (depth + 1) body (ρ.push (.neutral (.var depth vd) []))
      let tB ← inferVal kE ℓ fuel (depth + 1) tbt
      let .sort w ← whnf kE ℓ fuel true (depth + 1) tB | none
      some (.sort (u.imax w))
    | .neutral h sp => do
      let th ←
        match h with
        | .var _ ty => some ty
        | .const pos fls => do
          let (_, ty) ← getConstType kE pos
          eval kE ℓ fuel ty (VEnv.mk fls [])
        | .ind pos _ fls _ _ =>
          match kE[pos]? with
          | some (.inductive kI) => some (.sort (kI.level.inst fls))
          | _ => none
        | .ctor pos s c fls vps vfds _ =>
          match kE[pos]? with
          | some (.inductive kI) => do
            let kc ← kI.ctors[s]?.bind (·[c]?)
            let vis ← kc.targetIndices.mapM
              (eval kE ℓ fuel · (VEnv.mk fls (vfds.toList.reverse ++ vps.toList.reverse)))
            some (.neutral (.ind pos s fls vps vis) [])
          | _ => none
        | .recr pos sNat _ _ _ vms _ vis vmaj =>
          match kE[pos]? with
          | some (.inductive kI) => do
            let motive ← vms[kI.motiveIdx sNat]?
            let r1 ← vis.foldlM (apply kE ℓ fuel) motive
            apply kE ℓ fuel r1 vmaj
          | _ => none
        | .structProj pos s f fls vps vmaj =>
          match kE[pos]? with
          | some (.inductive kI) => do
            let kc ← kI.ctors[s]?.bind (·[0]?)
            let fd ← kc.ordinary[f]?
            let prevProjs := Array.ofFn fun i : Fin f =>
              Val.neutral (.structProj pos s i.val fls vps vmaj) []
            eval kE ℓ fuel fd.type (VEnv.mk fls (prevProjs.toList.reverse ++ vps.toList.reverse))
          | _ => none
        | .quot _ fl _ _ => some (.sort fl)
        | .quotMk pos fl vα vr _ => some (.neutral (.quot pos fl vα vr) [])
        | .quotLift _ _ _ _ _ vβ _ _ _ => some vβ
        | .quotInd _ _ _ _ vβ _ va => apply kE ℓ fuel vβ va
      foldrSpineM (fun tf va => do
        match tf with
        -- Removable check #9: instantiate `Val.lamType` without domain WHNF!
        | .lamType _ ρ' body' => inferOnly kE ℓ fuel depth body' (ρ'.push va)
        | _ =>
          match ← whnf kE ℓ fuel true depth tf with
          | .pi _ ρ' body' => eval kE ℓ fuel body' (ρ'.push va)
          | .lamType _ ρ' body' => inferOnly kE ℓ fuel depth body' (ρ'.push va)
          | _ => none) th sp

/-- Conditional infer-only on a `KExpr` in `ρ` (assumes `e[ρ]` is well-typed). -/
def inferOnly (kE : KEnv) (ℓ : Nat) : Nat → Nat → KExpr → VEnv → Option Val
  | 0, _, _, _ => none
  | fuel + 1, depth, e, ρ =>
    match e with
    | .bvar idx => do
      let v ← ρ.values[idx]?
      inferVal kE ℓ fuel depth v
    | .sort fl => some (.sort (fl.inst ρ.levels).succ)
    | .lam dom body => do
      let vd ← eval kE ℓ fuel dom ρ
      some (.lamType vd ρ body)
    | .forallE dom body => do
      let td ← inferOnly kE ℓ fuel depth dom ρ
      let .sort u ← whnf kE ℓ fuel true depth td | none
      let vd ← eval kE ℓ fuel dom ρ
      let tb ← inferOnly kE ℓ fuel (depth + 1) body (ρ.push (.neutral (.var depth vd) []))
      let .sort w ← whnf kE ℓ fuel true (depth + 1) tb | none
      some (.sort (u.imax w))
    | .letE _ val body => do
      let vv ← eval kE ℓ fuel val ρ
      inferOnly kE ℓ fuel depth body (ρ.push vv)
    | .app f a => do
      let tf ← inferOnly kE ℓ fuel depth f ρ
      let va ← eval kE ℓ fuel a ρ
      match tf with
      -- Removable check #9: instantiate `Val.lamType` without domain WHNF!
      | .lamType _ ρ' body' => inferOnly kE ℓ fuel depth body' (ρ'.push va)
      | _ =>
        match ← whnf kE ℓ fuel true depth tf with
        | .pi _ ρ' body' => eval kE ℓ fuel body' (ρ'.push va)
        | .lamType _ ρ' body' => inferOnly kE ℓ fuel depth body' (ρ'.push va)
        | _ => none
    | .const pos fls => do
      let (_, ty) ← getConstType kE pos
      eval kE ℓ fuel ty (VEnv.mk (fls.map (·.inst ρ.levels)) [])
    | .ind pos _ fls _ _ =>
      match kE[pos]? with
      | some (.inductive kI) => some (.sort (kI.level.inst (fls.map (·.inst ρ.levels))))
      | _ => none
    | .ctor pos s c fls ps fds _ =>
      match kE[pos]? with
      | some (.inductive kI) => do
        let kc ← kI.ctors[s]?.bind (·[c]?)
        let ls' := fls.map (·.inst ρ.levels)
        let vps ← ps.mapM (eval kE ℓ fuel · ρ)
        let vfds ← fds.mapM (eval kE ℓ fuel · ρ)
        let vis ← kc.targetIndices.mapM
          (eval kE ℓ fuel · (VEnv.mk ls' (vfds.toList.reverse ++ vps.toList.reverse)))
        some (.neutral (.ind pos s ls' vps vis) [])
      | _ => none
    | .recr pos sNat _ _ _ ms _ is maj =>
      match kE[pos]? with
      | some (.inductive kI) => do
        let mExpr ← ms[kI.motiveIdx sNat]?
        let vm ← eval kE ℓ fuel mExpr ρ
        let vis ← is.mapM (eval kE ℓ fuel · ρ)
        let vmaj ← eval kE ℓ fuel maj ρ
        let r1 ← vis.foldlM (apply kE ℓ fuel) vm
        apply kE ℓ fuel r1 vmaj
      | _ => none
    | .quot _ fl _ _ => some (.sort (fl.inst ρ.levels))
    | .quotMk pos fl α r _ => do
      let vα ← eval kE ℓ fuel α ρ
      let vr ← eval kE ℓ fuel r ρ
      some (.neutral (.quot pos (fl.inst ρ.levels) vα vr) [])
    | .quotLift _ _ _ _ _ β _ _ _ => eval kE ℓ fuel β ρ
    | .quotInd _ _ _ _ β _ a => do
      let vβ ← eval kE ℓ fuel β ρ
      let va ← eval kE ℓ fuel a ρ
      apply kE ℓ fuel vβ va

/-- Strong definitional equality (`DefEqSpec`) on runtime values `v₁, v₂`.
Also serves as type conversion (`TypeEqSpec`) when both endpoints are types.
Removes checks #1 (`conv_lambdas` body-type), #2 (`conv_eta` body-type), #3 (second exposed Π),
and #10 (structure-η major recheck). -/
def conv (kE : KEnv) (ℓ : Nat) : Nat → Nat → Val → Val → Bool
  | 0, _, _, _ => false
  | fuel + 1, depth, v₁, v₂ =>
    if v₁ == v₂ then true
    else
      match whnf kE ℓ fuel false depth v₁, whnf kE ℓ fuel false depth v₂ with
      | some w₁, some w₂ =>
        if w₁ == w₂ then true
        else
          -- Try proof irrelevance (strong: requires `w₁ : T₁ : Prop` and `conv T₁ T₂`)
          let tryProofIrrel : Bool :=
            match inferVal kE ℓ fuel depth w₁ with
            | some t₁ =>
              match inferVal kE ℓ fuel depth t₁ with
              | some s₁ =>
                match whnf kE ℓ fuel true depth s₁ with
                | some (.sort u₁) =>
                  if kLevelEq ℓ u₁ .zero then
                    match inferVal kE ℓ fuel depth w₂ with
                    | some t₂ => conv kE ℓ fuel depth t₁ t₂
                    | none => false
                  else false
                | _ => false
              | none => false
            | none => false
          -- Structural cases on weak-head forms
          match w₁, w₂ with
          | .sort l₁, .sort l₂ => kLevelEq ℓ l₁ l₂
          -- Π / lamType (removable check #3: single domain comparison, no second exposed Π check)
          | .pi d₁ ρ₁ b₁, .pi d₂ ρ₂ b₂ =>
            match eval kE ℓ fuel d₁ ρ₁, eval kE ℓ fuel d₂ ρ₂ with
            | some vd₁, some vd₂ =>
              if conv kE ℓ fuel depth vd₁ vd₂ then
                let x := Val.neutral (.var depth vd₁) []
                match eval kE ℓ fuel b₁ (ρ₁.push x), eval kE ℓ fuel b₂ (ρ₂.push x) with
                | some vb₁, some vb₂ => conv kE ℓ fuel (depth + 1) vb₁ vb₂
                | _, _ => false
              else false
            | _, _ => false
          | .pi d₁ ρ₁ b₁, .lamType vd₂ ρ₂ b₂ =>
            match eval kE ℓ fuel d₁ ρ₁ with
            | some vd₁ =>
              if conv kE ℓ fuel depth vd₁ vd₂ then
                let x := Val.neutral (.var depth vd₁) []
                match eval kE ℓ fuel b₁ (ρ₁.push x),
                      inferOnly kE ℓ fuel (depth + 1) b₂ (ρ₂.push x) with
                | some vb₁, some vb₂ => conv kE ℓ fuel (depth + 1) vb₁ vb₂
                | _, _ => false
              else false
            | none => false
          | .lamType vd₁ ρ₁ b₁, .pi d₂ ρ₂ b₂ =>
            match eval kE ℓ fuel d₂ ρ₂ with
            | some vd₂ =>
              if conv kE ℓ fuel depth vd₁ vd₂ then
                let x := Val.neutral (.var depth vd₁) []
                match inferOnly kE ℓ fuel (depth + 1) b₁ (ρ₁.push x),
                      eval kE ℓ fuel b₂ (ρ₂.push x) with
                | some vb₁, some vb₂ => conv kE ℓ fuel (depth + 1) vb₁ vb₂
                | _, _ => false
              else false
            | none => false
          | .lamType vd₁ ρ₁ b₁, .lamType vd₂ ρ₂ b₂ =>
            if conv kE ℓ fuel depth vd₁ vd₂ then
              let x := Val.neutral (.var depth vd₁) []
              match inferOnly kE ℓ fuel (depth + 1) b₁ (ρ₁.push x),
                    inferOnly kE ℓ fuel (depth + 1) b₂ (ρ₂.push x) with
              | some vb₁, some vb₂ => conv kE ℓ fuel (depth + 1) vb₁ vb₂
              | _, _ => false
            else false
          -- Lambdas (removable check #1: no body-type inference or comparison)
          | .lam d₁ ρ₁ b₁, .lam d₂ ρ₂ b₂ =>
            if tryProofIrrel then true
            else
              match eval kE ℓ fuel d₁ ρ₁, eval kE ℓ fuel d₂ ρ₂ with
              | some vd₁, some vd₂ =>
                if conv kE ℓ fuel depth vd₁ vd₂ then
                  let x := Val.neutral (.var depth vd₁) []
                  match eval kE ℓ fuel b₁ (ρ₁.push x), eval kE ℓ fuel b₂ (ρ₂.push x) with
                  | some vb₁, some vb₂ => conv kE ℓ fuel (depth + 1) vb₁ vb₂
                  | _, _ => false
                else false
              | _, _ => false
          -- Function η left (removable check #2: domain check retained, no body-type ops)
          | .lam d₁ ρ₁ b₁, w₂ =>
            if tryProofIrrel then true
            else
              -- First check if w₂ is a delta-unfoldable def; if so unfold it before η!
              match getDefInfo kE w₂ with
              | some (_, fls₂, val₂, _, sp₂) =>
                match (do
                  let vb ← eval kE ℓ fuel val₂ (VEnv.mk fls₂ [])
                  foldrSpineM (apply kE ℓ fuel) vb sp₂) with
                | some w₂' => conv kE ℓ fuel depth w₁ w₂'
                | none => false
              | none =>
                match eval kE ℓ fuel d₁ ρ₁, inferVal kE ℓ fuel depth w₂ with
                | some vd₁, some t₂ =>
                  let dom₂? : Option Val :=
                    match whnf kE ℓ fuel true depth t₂ with
                    | some (.pi d₂ ρ₂ _) => eval kE ℓ fuel d₂ ρ₂
                    | some (.lamType vd₂ _ _) => some vd₂
                    | _ => none
                  match dom₂? with
                  | some vd₂ =>
                    if conv kE ℓ fuel depth vd₁ vd₂ then
                      let x := Val.neutral (.var depth vd₁) []
                      match eval kE ℓ fuel b₁ (ρ₁.push x), apply kE ℓ fuel w₂ x with
                      | some vb₁, some vb₂ => conv kE ℓ fuel (depth + 1) vb₁ vb₂
                      | _, _ => false
                    else false
                  | none => false
                | _, _ => false
          -- Function η right
          | w₁, .lam _ _ _ =>
            if tryProofIrrel then true
            else
              match getDefInfo kE w₁ with
              | some (_, fls₁, val₁, _, sp₁) =>
                match (do
                  let vb ← eval kE ℓ fuel val₁ (VEnv.mk fls₁ [])
                  foldrSpineM (apply kE ℓ fuel) vb sp₁) with
                | some w₁' => conv kE ℓ fuel depth w₁' w₂
                | none => false
              | none => conv kE ℓ fuel depth w₂ w₁
          -- Both non-sort, non-Π, non-λ (neutrals or mismatched)
          | _, _ =>
            if tryProofIrrel then true
            else
              -- Lazy delta unfolding by height (same-head spine check first)
              match getDefInfo kE w₁, getDefInfo kE w₂ with
              | some (pos₁, fls₁, val₁, h₁, sp₁), some (pos₂, fls₂, val₂, h₂, sp₂) =>
                if pos₁ == pos₂ && kLevelsEq ℓ fls₁ fls₂ &&
                    all2List (conv kE ℓ fuel depth) sp₁ sp₂ then true
                else if h₁ > h₂ then
                  match (do
                    let vb ← eval kE ℓ fuel val₁ (VEnv.mk fls₁ [])
                    foldrSpineM (apply kE ℓ fuel) vb sp₁) with
                  | some w₁' => conv kE ℓ fuel depth w₁' w₂
                  | none => false
                else if h₂ > h₁ then
                  match (do
                    let vb ← eval kE ℓ fuel val₂ (VEnv.mk fls₂ [])
                    foldrSpineM (apply kE ℓ fuel) vb sp₂) with
                  | some w₂' => conv kE ℓ fuel depth w₁ w₂'
                  | none => false
                else
                  match (do
                    let vb₁ ← eval kE ℓ fuel val₁ (VEnv.mk fls₁ [])
                    let w₁' ← foldrSpineM (apply kE ℓ fuel) vb₁ sp₁
                    let vb₂ ← eval kE ℓ fuel val₂ (VEnv.mk fls₂ [])
                    let w₂' ← foldrSpineM (apply kE ℓ fuel) vb₂ sp₂
                    pure (w₁', w₂')) with
                  | some (w₁', w₂') => conv kE ℓ fuel depth w₁' w₂'
                  | none => false
              | some (_, fls₁, val₁, _, sp₁), none =>
                match (do
                  let vb ← eval kE ℓ fuel val₁ (VEnv.mk fls₁ [])
                  foldrSpineM (apply kE ℓ fuel) vb sp₁) with
                | some w₁' => conv kE ℓ fuel depth w₁' w₂
                | none => false
              | none, some (_, fls₂, val₂, _, sp₂) =>
                match (do
                  let vb ← eval kE ℓ fuel val₂ (VEnv.mk fls₂ [])
                  foldrSpineM (apply kE ℓ fuel) vb sp₂) with
                | some w₂' => conv kE ℓ fuel depth w₁ w₂'
                | none => false
              | none, none =>
                -- Rigid neutral head + spine congruence
                let headEq : Bool :=
                  match w₁, w₂ with
                  | .neutral h₁ sp₁, .neutral h₂ sp₂ =>
                    let hOk : Bool :=
                      match h₁, h₂ with
                      | .var l₁ _, .var l₂ _ => l₁ == l₂
                      | .const p₁ ls₁, .const p₂ ls₂ =>
                        p₁ == p₂ && kLevelsEq ℓ ls₁ ls₂
                      | .ind p₁ s₁ ls₁ ps₁ is₁, .ind p₂ s₂ ls₂ ps₂ is₂ =>
                        p₁ == p₂ && s₁ == s₂ && kLevelsEq ℓ ls₁ ls₂ &&
                        all2Arr (conv kE ℓ fuel depth) ps₁ ps₂ &&
                        all2Arr (conv kE ℓ fuel depth) is₁ is₂
                      | .ctor p₁ s₁ c₁ ls₁ ps₁ fds₁ rec₁, .ctor p₂ s₂ c₂ ls₂ ps₂ fds₂ rec₂ =>
                        p₁ == p₂ && s₁ == s₂ && c₁ == c₂ && kLevelsEq ℓ ls₁ ls₂ &&
                        all2Arr (conv kE ℓ fuel depth) ps₁ ps₂ &&
                        all2Arr (conv kE ℓ fuel depth) fds₁ fds₂ &&
                        all2Arr (conv kE ℓ fuel depth) rec₁ rec₂
                      | .recr p₁ s₁ ls₁ l₁ ps₁ ms₁ mins₁ is₁ m₁,
                        .recr p₂ s₂ ls₂ l₂ ps₂ ms₂ mins₂ is₂ m₂ =>
                        p₁ == p₂ && s₁ == s₂ && kLevelsEq ℓ ls₁ ls₂ && kLevelEq ℓ l₁ l₂ &&
                        all2Arr (conv kE ℓ fuel depth) ps₁ ps₂ &&
                        all2Arr (conv kE ℓ fuel depth) ms₁ ms₂ &&
                        all2Arr (conv kE ℓ fuel depth) mins₁ mins₂ &&
                        all2Arr (conv kE ℓ fuel depth) is₁ is₂ &&
                        conv kE ℓ fuel depth m₁ m₂
                      | .structProj p₁ s₁ f₁ ls₁ ps₁ m₁, .structProj p₂ s₂ f₂ ls₂ ps₂ m₂ =>
                        p₁ == p₂ && s₁ == s₂ && f₁ == f₂ && kLevelsEq ℓ ls₁ ls₂ &&
                        all2Arr (conv kE ℓ fuel depth) ps₁ ps₂ &&
                        conv kE ℓ fuel depth m₁ m₂
                      | .quot p₁ l₁ α₁ r₁, .quot p₂ l₂ α₂ r₂ =>
                        p₁ == p₂ && kLevelEq ℓ l₁ l₂ &&
                        conv kE ℓ fuel depth α₁ α₂ && conv kE ℓ fuel depth r₁ r₂
                      | .quotMk p₁ l₁ α₁ r₁ a₁, .quotMk p₂ l₂ α₂ r₂ a₂ =>
                        p₁ == p₂ && kLevelEq ℓ l₁ l₂ &&
                        conv kE ℓ fuel depth α₁ α₂ && conv kE ℓ fuel depth r₁ r₂ &&
                        conv kE ℓ fuel depth a₁ a₂
                      | .quotLift p₁ l₁₁ l₁₂ α₁ r₁ β₁ f₁ h₁ a₁,
                        .quotLift p₂ l₂₁ l₂₂ α₂ r₂ β₂ f₂ h₂ a₂ =>
                        p₁ == p₂ && kLevelEq ℓ l₁₁ l₂₁ && kLevelEq ℓ l₁₂ l₂₂ &&
                        conv kE ℓ fuel depth α₁ α₂ && conv kE ℓ fuel depth r₁ r₂ &&
                        conv kE ℓ fuel depth β₁ β₂ && conv kE ℓ fuel depth f₁ f₂ &&
                        conv kE ℓ fuel depth h₁ h₂ && conv kE ℓ fuel depth a₁ a₂
                      | .quotInd p₁ l₁ α₁ r₁ β₁ f₁ a₁, .quotInd p₂ l₂ α₂ r₂ β₂ f₂ a₂ =>
                        p₁ == p₂ && kLevelEq ℓ l₁ l₂ &&
                        conv kE ℓ fuel depth α₁ α₂ && conv kE ℓ fuel depth r₁ r₂ &&
                        conv kE ℓ fuel depth β₁ β₂ && conv kE ℓ fuel depth f₁ f₂ &&
                        conv kE ℓ fuel depth a₁ a₂
                      | _, _ => false
                    hOk && all2List (conv kE ℓ fuel depth) sp₁ sp₂
                  | _, _ => false
                if headEq then true
                else
                  -- Structure / unit η (removable check #10: no major recheck)
                  match inferVal kE ℓ fuel depth w₁, inferVal kE ℓ fuel depth w₂ with
                  | some t₁, some t₂ =>
                    match whnf kE ℓ fuel true depth t₁ with
                    | some (.neutral (.ind pos s fls vps _) []) =>
                      if s == 0 then
                        match kE[pos]? with
                        | some (.inductive kI) =>
                          if kI.isStructure then
                            if conv kE ℓ fuel depth (.neutral (.ind pos 0 fls vps #[]) []) t₂ then
                              match kI.ctors[0]?.bind (·[0]?) with
                              | some kc =>
                                (List.range kc.ordinary.size).all fun f =>
                                  conv kE ℓ fuel depth
                                    (.neutral (.structProj pos 0 f fls vps w₁) [])
                                    (.neutral (.structProj pos 0 f fls vps w₂) [])
                              | none => false
                            else false
                          else false
                        | _ => false
                      else false
                    | _ => false
                  | _, _ => false
      | _, _ => false

/-- Read back a runtime value `v` to a `KExpr` at binder depth `depth`. -/
def quote (kE : KEnv) (ℓ : Nat) : Nat → Nat → Val → Option KExpr
  | 0, _, _ => none
  | fuel + 1, depth, v =>
    match v with
    | .sort fl => some (.sort fl)
    | .lam dom ρ body => do
      let vd ← eval kE ℓ fuel dom ρ
      let qd ← quote kE ℓ fuel depth vd
      let vb ← eval kE ℓ fuel body (ρ.push (.neutral (.var depth vd) []))
      let qb ← quote kE ℓ fuel (depth + 1) vb
      some (.lam qd qb)
    | .pi dom ρ body => do
      let vd ← eval kE ℓ fuel dom ρ
      let qd ← quote kE ℓ fuel depth vd
      let vb ← eval kE ℓ fuel body (ρ.push (.neutral (.var depth vd) []))
      let qb ← quote kE ℓ fuel (depth + 1) vb
      some (.forallE qd qb)
    | .lamType vd ρ body => do
      let qd ← quote kE ℓ fuel depth vd
      let vb ← inferOnly kE ℓ fuel (depth + 1) body (ρ.push (.neutral (.var depth vd) []))
      let qb ← quote kE ℓ fuel (depth + 1) vb
      some (.forallE qd qb)
    | .neutral h sp => do
      let qh ←
        match h with
        | .var lvl _ =>
          if lvl < depth then some (.bvar (depth - 1 - lvl)) else none
        | .const pos fls => some (.const pos fls)
        | .ind pos s fls vps vis => do
          let qps ← vps.mapM (quote kE ℓ fuel depth)
          let qis ← vis.mapM (quote kE ℓ fuel depth)
          some (.ind pos s fls qps qis)
        | .ctor pos s c fls vps vfds vrec => do
          let qps ← vps.mapM (quote kE ℓ fuel depth)
          let qfds ← vfds.mapM (quote kE ℓ fuel depth)
          let qrec ← vrec.mapM (quote kE ℓ fuel depth)
          some (.ctor pos s c fls qps qfds qrec)
        | .recr pos sNat fls fl vps vms vmins vis vmaj => do
          let qps ← vps.mapM (quote kE ℓ fuel depth)
          let qms ← vms.mapM (quote kE ℓ fuel depth)
          let qmins ← vmins.mapM (quote kE ℓ fuel depth)
          let qis ← vis.mapM (quote kE ℓ fuel depth)
          let qmaj ← quote kE ℓ fuel depth vmaj
          some (.recr pos sNat fls fl qps qms qmins qis qmaj)
        | .structProj pos _ f fls vps vmaj =>
          match kE[pos]? with
          | some (.inductive kI) => do
            let qps ← vps.mapM (quote kE ℓ fuel depth)
            let qmaj ← quote kE ℓ fuel depth vmaj
            some (kQuoteStructProj pos kI fls qps f qmaj)
          | _ => none
        | .quot pos fl vα vr => do
          let qα ← quote kE ℓ fuel depth vα
          let qr ← quote kE ℓ fuel depth vr
          some (.quot pos fl qα qr)
        | .quotMk pos fl vα vr va => do
          let qα ← quote kE ℓ fuel depth vα
          let qr ← quote kE ℓ fuel depth vr
          let qa ← quote kE ℓ fuel depth va
          some (.quotMk pos fl qα qr qa)
        | .quotLift pos fl₁ fl₂ vα vr vβ vf vh va => do
          let qα ← quote kE ℓ fuel depth vα
          let qr ← quote kE ℓ fuel depth vr
          let qβ ← quote kE ℓ fuel depth vβ
          let qf ← quote kE ℓ fuel depth vf
          let qh ← quote kE ℓ fuel depth vh
          let qa ← quote kE ℓ fuel depth va
          some (.quotLift pos fl₁ fl₂ qα qr qβ qf qh qa)
        | .quotInd pos fl vα vr vβ vf va => do
          let qα ← quote kE ℓ fuel depth vα
          let qr ← quote kE ℓ fuel depth vr
          let qβ ← quote kE ℓ fuel depth vβ
          let qf ← quote kE ℓ fuel depth vf
          let qa ← quote kE ℓ fuel depth va
          some (.quotInd pos fl qα qr qβ qf qa)
      foldrSpineM (fun acc a => do
        let qa ← quote kE ℓ fuel depth a
        some (.app acc qa)) qh sp

/-- Full type inference of a raw `KExpr` in a certified value environment `ρ` (`EnvTyped`).
Certifies well-scopedness, denotability, and typing of the entire expression in `E[Γ]`. -/
def infer (kE : KEnv) (ℓ : Nat) : Nat → Nat → KExpr → VEnv → Option Val
  | 0, _, _, _ => none
  | fuel + 1, depth, e, ρ =>
    match e with
    | .bvar idx => do
      let v ← ρ.values[idx]?
      inferVal kE ℓ fuel depth v
    | .sort fl => do
      guard (checkLevelValid ρ.levels.size fl)
      let fl' := fl.inst ρ.levels
      some (.sort fl'.succ)
    | .const pos fls => do
      let (nlevels, ty) ← getConstType kE pos
      guard (fls.size == nlevels && checkLevelsValid ρ.levels.size fls)
      let ls' := fls.map (·.inst ρ.levels)
      eval kE ℓ fuel ty (VEnv.mk ls' [])
    | .ind pos s fls ps is =>
      match kE[pos]? with
      | some (.inductive kI) => do
        guard (fls.size == kI.nlevels && checkLevelsValid ρ.levels.size fls)
        let ls' := fls.map (·.inst ρ.levels)
        let idxTele ← kI.indices[s]?
        let vps ← checkTeleM (infer kE ℓ fuel depth · ρ) (eval kE ℓ fuel · ρ)
          (eval kE ℓ fuel) (conv kE ℓ fuel depth) ls' [] kI.params ps
        let _ ← checkTeleM (infer kE ℓ fuel depth · ρ) (eval kE ℓ fuel · ρ)
          (eval kE ℓ fuel) (conv kE ℓ fuel depth) ls' vps.toList.reverse idxTele is
        some (.sort (kI.level.inst ls'))
      | _ => none
    | .ctor pos s c fls ps fds recFds =>
      match kE[pos]? with
      | some (.inductive kI) => do
        guard (fls.size == kI.nlevels && checkLevelsValid ρ.levels.size fls)
        let ls' := fls.map (·.inst ρ.levels)
        let kc ← kI.ctors[s]?.bind (·[c]?)
        let vps ← checkTeleM (infer kE ℓ fuel depth · ρ) (eval kE ℓ fuel · ρ)
          (eval kE ℓ fuel) (conv kE ℓ fuel depth) ls' [] kI.params ps
        let vfds ← checkTeleM (infer kE ℓ fuel depth · ρ) (eval kE ℓ fuel · ρ)
          (eval kE ℓ fuel) (conv kE ℓ fuel depth) ls' vps.toList.reverse
          (kc.ordinary.map (·.type)) fds
        guard (recFds.size == kc.recursive.size)
        let rfEnv := VEnv.mk ls' (vfds.toList.reverse ++ vps.toList.reverse)
        let _ ← (Array.ofFn fun idx : Fin kc.recursive.size => idx).mapM fun idx => do
          let arg ← recFds[idx.val]?
          let tArg ← infer kE ℓ fuel depth arg ρ
          let tExp ← eval kE ℓ fuel (kRecFieldTypeExpr pos kI kc.ordinary.size kc.recursive[idx]) rfEnv
          guard (conv kE ℓ fuel depth tArg tExp)
          pure ()
        let vis ← kc.targetIndices.mapM (eval kE ℓ fuel · rfEnv)
        some (.neutral (.ind pos s ls' vps vis) [])
      | _ => none
    | .recr pos sNat fls fl ps ms mins is maj =>
      match kE[pos]? with
      | some (.inductive kI) => do
        guard (fls.size == kI.nlevels && checkLevelsValid ρ.levels.size fls && checkLevelValid ρ.levels.size fl)
        let ls' := fls.map (·.inst ρ.levels)
        let l' := fl.inst ρ.levels
        guard (kI.recAllowed ℓ ls' l')
        let vps ← checkTeleM (infer kE ℓ fuel depth · ρ) (eval kE ℓ fuel · ρ)
          (eval kE ℓ fuel) (conv kE ℓ fuel depth) ls' [] kI.params ps
        guard (ms.size == kI.motiveCount)
        let psRev := vps.toList.reverse
        -- Check primary motives
        let _ ← (Array.ofFn fun s₀ : Fin kI.nsorts => s₀).mapM fun s₀ => do
          let idxTele ← kI.indices[s₀.val]?
          let mExpr ← ms[s₀.val]?
          let tm ← infer kE ℓ fuel depth mExpr ρ
          let exp ← eval kE ℓ fuel
            (kMotiveTypeExpr pos s₀.val kI.nlevels kI.params.size idxTele)
            (VEnv.mk (ls'.push l') psRev)
          guard (conv kE ℓ fuel depth tm exp)
          pure ()
        -- Check auxiliary motives
        let _ ← (Array.ofFn fun a : Fin kI.nnested => a).mapM fun a => do
          let kaux := kI.auxSorts[a]
          let some (KEntry.inductive kIa) := kE[kaux.containerPos]? | none
          let idxTele ← kIa.indices[kaux.sort]?
          let auxLs := kaux.levels.map (·.inst ls')
          let vauxPs ← kaux.params.mapM (eval kE ℓ fuel · (VEnv.mk ls' psRev))
          let mExpr ← ms[kI.nsorts + a.val]?
          let tm ← infer kE ℓ fuel depth mExpr ρ
          let exp ← eval kE ℓ fuel
            (kMotiveTypeExpr kaux.containerPos kaux.sort kIa.nlevels kIa.params.size idxTele)
            (VEnv.mk (auxLs.push l') vauxPs.toList.reverse)
          guard (conv kE ℓ fuel depth tm exp)
          pure ()
        let vms ← ms.mapM (eval kE ℓ fuel · ρ)
        guard (mins.size == kI.minorCount)
        let caseEnv := VEnv.mk ls' (psRev ++ vms.toList.reverse)
        -- Check primary minors
        let _ ← (Array.ofFn fun s₀ : Fin kI.nsorts => s₀).mapM fun s₀ => do
          let cs := kI.ctors[s₀]
          (Array.ofFn fun c : Fin cs.size => c).mapM fun c => do
            let minExpr ← mins[kI.minorIdx (.inl s₀.val) c.val]?
            let tmin ← infer kE ℓ fuel depth minExpr ρ
            let exp ← eval kE ℓ fuel (kPrimaryCaseFnTypeExpr pos s₀.val c.val kI) caseEnv
            guard (conv kE ℓ fuel depth tmin exp)
            pure ()
        -- Check auxiliary minors
        let _ ← (Array.ofFn fun a : Fin kI.nnested => a).mapM fun a => do
          let kaux := kI.auxSorts[a]
          (Array.ofFn fun c : Fin kaux.ctors.size => c).mapM fun c => do
            let minExpr ← mins[kI.minorIdx (.inr a.val) c.val]?
            let tmin ← infer kE ℓ fuel depth minExpr ρ
            let exp ← eval kE ℓ fuel (kAuxCaseFnTypeExpr kE pos a.val c.val kI) caseEnv
            guard (conv kE ℓ fuel depth tmin exp)
            pure ()
        -- Check target indices and major premise
        let (vis, expectedMajTy) ←
          match sNat with
          | .inl s₀ => do
            let idxTele ← kI.indices[s₀]?
            let vis ← checkTeleM (infer kE ℓ fuel depth · ρ) (eval kE ℓ fuel · ρ)
              (eval kE ℓ fuel) (conv kE ℓ fuel depth) ls' psRev idxTele is
            pure (vis, Val.neutral (.ind pos s₀ ls' vps vis) [])
          | .inr a => do
            let kaux ← kI.auxSorts[a]?
            let some (KEntry.inductive kIa) := kE[kaux.containerPos]? | none
            let idxTele ← kIa.indices[kaux.sort]?
            let auxLs := kaux.levels.map (·.inst ls')
            let vauxPs ← kaux.params.mapM (eval kE ℓ fuel · (VEnv.mk ls' psRev))
            let vis ← checkTeleM (infer kE ℓ fuel depth · ρ) (eval kE ℓ fuel · ρ)
              (eval kE ℓ fuel) (conv kE ℓ fuel depth) auxLs vauxPs.toList.reverse idxTele is
            pure (vis, Val.neutral (.ind kaux.containerPos kaux.sort auxLs vauxPs vis) [])
        let tmaj ← infer kE ℓ fuel depth maj ρ
        guard (conv kE ℓ fuel depth tmaj expectedMajTy)
        let vmaj ← eval kE ℓ fuel maj ρ
        let motive ← vms[kI.motiveIdx sNat]?
        let r1 ← vis.foldlM (apply kE ℓ fuel) motive
        apply kE ℓ fuel r1 vmaj
      | _ => none
    | .quot pos fl α r =>
      match kE[pos]? with
      | some (.quot _) => do
        guard (checkLevelValid ρ.levels.size fl)
        let l' := fl.inst ρ.levels
        let tα ← infer kE ℓ fuel depth α ρ
        guard (conv kE ℓ fuel depth tα (.sort l'))
        let vα ← eval kE ℓ fuel α ρ
        let tr ← infer kE ℓ fuel depth r ρ
        let relTy ← eval kE ℓ fuel kQuotRelTypeExpr (VEnv.mk #[l'] [vα])
        guard (conv kE ℓ fuel depth tr relTy)
        some (.sort l')
      | _ => none
    | .quotMk pos fl α r a =>
      match kE[pos]? with
      | some (.quot _) => do
        guard (checkLevelValid ρ.levels.size fl)
        let l' := fl.inst ρ.levels
        let tα ← infer kE ℓ fuel depth α ρ
        guard (conv kE ℓ fuel depth tα (.sort l'))
        let vα ← eval kE ℓ fuel α ρ
        let tr ← infer kE ℓ fuel depth r ρ
        let relTy ← eval kE ℓ fuel kQuotRelTypeExpr (VEnv.mk #[l'] [vα])
        guard (conv kE ℓ fuel depth tr relTy)
        let vr ← eval kE ℓ fuel r ρ
        let ta ← infer kE ℓ fuel depth a ρ
        guard (conv kE ℓ fuel depth ta vα)
        some (.neutral (.quot pos l' vα vr) [])
      | _ => none
    | .quotLift pos fl₁ fl₂ α r β f h a =>
      match kE[pos]? with
      | some (.quot eqPos) => do
        guard (checkLevelValid ρ.levels.size fl₁ && checkLevelValid ρ.levels.size fl₂)
        let l₁' := fl₁.inst ρ.levels
        let l₂' := fl₂.inst ρ.levels
        let tα ← infer kE ℓ fuel depth α ρ
        guard (conv kE ℓ fuel depth tα (.sort l₁'))
        let vα ← eval kE ℓ fuel α ρ
        let tr ← infer kE ℓ fuel depth r ρ
        let relTy ← eval kE ℓ fuel kQuotRelTypeExpr (VEnv.mk #[l₁'] [vα])
        guard (conv kE ℓ fuel depth tr relTy)
        let vr ← eval kE ℓ fuel r ρ
        let tβ ← infer kE ℓ fuel depth β ρ
        guard (conv kE ℓ fuel depth tβ (.sort l₂'))
        let vβ ← eval kE ℓ fuel β ρ
        let tf ← infer kE ℓ fuel depth f ρ
        let arrTy ← eval kE ℓ fuel kArrowExpr (VEnv.mk #[] [vβ, vα])
        guard (conv kE ℓ fuel depth tf arrTy)
        let vf ← eval kE ℓ fuel f ρ
        let th ← infer kE ℓ fuel depth h ρ
        let compatTy ← eval kE ℓ fuel (kQuotCompatTypeExpr eqPos)
          (VEnv.mk #[l₁', l₂'] [vf, vβ, vr, vα])
        guard (conv kE ℓ fuel depth th compatTy)
        let ta ← infer kE ℓ fuel depth a ρ
        guard (conv kE ℓ fuel depth ta (.neutral (.quot pos l₁' vα vr) []))
        some vβ
      | _ => none
    | .quotInd pos fl α r β f a =>
      match kE[pos]? with
      | some (.quot _) => do
        guard (checkLevelValid ρ.levels.size fl)
        let l' := fl.inst ρ.levels
        let tα ← infer kE ℓ fuel depth α ρ
        guard (conv kE ℓ fuel depth tα (.sort l'))
        let vα ← eval kE ℓ fuel α ρ
        let tr ← infer kE ℓ fuel depth r ρ
        let relTy ← eval kE ℓ fuel kQuotRelTypeExpr (VEnv.mk #[l'] [vα])
        guard (conv kE ℓ fuel depth tr relTy)
        let vr ← eval kE ℓ fuel r ρ
        let tβ ← infer kE ℓ fuel depth β ρ
        let motTy ← eval kE ℓ fuel (kQuotMotiveTypeExpr pos) (VEnv.mk #[l'] [vr, vα])
        guard (conv kE ℓ fuel depth tβ motTy)
        let vβ ← eval kE ℓ fuel β ρ
        let tf ← infer kE ℓ fuel depth f ρ
        let minTy ← eval kE ℓ fuel (kQuotMinorTypeExpr pos) (VEnv.mk #[l'] [vβ, vr, vα])
        guard (conv kE ℓ fuel depth tf minTy)
        let ta ← infer kE ℓ fuel depth a ρ
        guard (conv kE ℓ fuel depth ta (.neutral (.quot pos l' vα vr) []))
        let va ← eval kE ℓ fuel a ρ
        apply kE ℓ fuel vβ va
      | _ => none
    | .app f a => do
      let tf ← infer kE ℓ fuel depth f ρ
      let ta ← infer kE ℓ fuel depth a ρ
      match tf with
      | .lamType vd ρ' body' => do
        -- Removable check #3 & #9: single domain check, no domain WHNF on lamType!
        guard (conv kE ℓ fuel depth ta vd)
        let va ← eval kE ℓ fuel a ρ
        inferOnly kE ℓ fuel depth body' (ρ'.push va)
      | _ =>
        match ← whnf kE ℓ fuel true depth tf with
        | .pi dom ρ' body' => do
          let vd ← eval kE ℓ fuel dom ρ'
          guard (conv kE ℓ fuel depth ta vd)
          let va ← eval kE ℓ fuel a ρ
          eval kE ℓ fuel body' (ρ'.push va)
        | .lamType vd ρ' body' => do
          guard (conv kE ℓ fuel depth ta vd)
          let va ← eval kE ℓ fuel a ρ
          inferOnly kE ℓ fuel depth body' (ρ'.push va)
        | _ => none
    | .lam dom body => do
      let td ← infer kE ℓ fuel depth dom ρ
      let .sort _ ← whnf kE ℓ fuel true depth td | none
      let vd ← eval kE ℓ fuel dom ρ
      let _ ← infer kE ℓ fuel (depth + 1) body (ρ.push (.neutral (.var depth vd) []))
      some (.lamType vd ρ body)
    | .forallE dom body => do
      let td ← infer kE ℓ fuel depth dom ρ
      let .sort u ← whnf kE ℓ fuel true depth td | none
      let vd ← eval kE ℓ fuel dom ρ
      let tb ← infer kE ℓ fuel (depth + 1) body (ρ.push (.neutral (.var depth vd) []))
      let .sort w ← whnf kE ℓ fuel true (depth + 1) tb | none
      some (.sort (u.imax w))
    | .letE ty val body => do
      let tty ← infer kE ℓ fuel depth ty ρ
      let .sort _ ← whnf kE ℓ fuel true depth tty | none
      let vty ← eval kE ℓ fuel ty ρ
      let tval ← infer kE ℓ fuel depth val ρ
      guard (conv kE ℓ fuel depth tval vty)
      let vval ← eval kE ℓ fuel val ρ
      infer kE ℓ fuel depth body (ρ.push vval)

end

/-- Type conversion wrapper (`TypeEqSpec`). Directly delegates to strong `conv`. -/
def convTypes (kE : KEnv) (ℓ fuel depth : Nat) (v₁ v₂ : Val) : Bool :=
  conv kE ℓ fuel depth v₁ v₂

end Metalean.Checker.Value
