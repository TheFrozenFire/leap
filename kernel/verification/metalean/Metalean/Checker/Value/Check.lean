/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.NoRec
public import Metalean.SetSemantics.Consistency.Main
import Metalean.Typing.Env
import Metalean.Typing.Inductive
import Metalean.Typing.Telescope
import Metalean.Syntax.Eq

@[expose] public section

namespace Metalean.Checker.Value

open CategoryTheory
open Metalean.Checker.Fast (FLevel)

/-! ### Pure declaration syntax (`KDecl`), definition height, and `KEq` -/

/-- Pure declaration submitted to the value-based Lean kernel. -/
inductive KDecl where
  | axiom (nlevels : Nat) (ty : KExpr)
  | def (nlevels : Nat) (ty val : KExpr) (hintHeight? : Option Nat := none)
  | theorem (nlevels : Nat) (ty val : KExpr)
  | opaque (nlevels : Nat) (ty val : KExpr)
  | quot (eqPos : Nat)
  | inductive (I : KInductive)
  deriving Inhabited

mutual
/-- Compute maximum height of definitions referenced by `e`, used for δ-unfolding priority. -/
def kExprMaxHeight (kE : KEnv) : KExpr → Nat
  | .bvar _ | .sort _ | .head _ => 0
  | .const pos _ =>
    match kE[pos]? with
    | some (.def _ _ _ h) => h
    | _ => 0
  | .ind _ _ _ ps is => max (kExprArrMaxHeight kE ps) (kExprArrMaxHeight kE is)
  | .ctor _ _ _ _ ps fds recFds =>
    max (kExprArrMaxHeight kE ps) (max (kExprArrMaxHeight kE fds) (kExprArrMaxHeight kE recFds))
  | .recr _ _ _ _ ps ms mins is maj =>
    max (kExprArrMaxHeight kE ps)
      (max (kExprArrMaxHeight kE ms)
        (max (kExprArrMaxHeight kE mins) (max (kExprArrMaxHeight kE is) (kExprMaxHeight kE maj))))
  | .quot _ _ α r => max (kExprMaxHeight kE α) (kExprMaxHeight kE r)
  | .quotMk _ _ α r a => max (kExprMaxHeight kE α) (max (kExprMaxHeight kE r) (kExprMaxHeight kE a))
  | .quotLift _ _ _ α r β f h a =>
    max (kExprMaxHeight kE α) (max (kExprMaxHeight kE r) (max (kExprMaxHeight kE β)
      (max (kExprMaxHeight kE f) (max (kExprMaxHeight kE h) (kExprMaxHeight kE a)))))
  | .quotInd _ _ α r β f a =>
    max (kExprMaxHeight kE α) (max (kExprMaxHeight kE r) (max (kExprMaxHeight kE β)
      (max (kExprMaxHeight kE f) (kExprMaxHeight kE a))))
  | .natLit _ _ | .strLit _ _ => 0
  | .proj _ _ _ _ e => kExprMaxHeight kE e
  | .app f a => max (kExprMaxHeight kE f) (kExprMaxHeight kE a)
  | .lam t b | .forallE t b => max (kExprMaxHeight kE t) (kExprMaxHeight kE b)
  | .letE t v b => max (kExprMaxHeight kE t) (max (kExprMaxHeight kE v) (kExprMaxHeight kE b))

def kExprListMaxHeight (kE : KEnv) : List KExpr → Nat
  | [] => 0
  | x :: xs => max (kExprMaxHeight kE x) (kExprListMaxHeight kE xs)

def kExprArrMaxHeight (kE : KEnv) (xs : Array KExpr) : Nat :=
  kExprListMaxHeight kE xs.toList
end

/-- Structural check that a `KInductive` is literally `Eq.block`. -/
def KEq.isEq (kI : KInductive) : Bool :=
  kI.nlevels == 1 &&
  KExpr.beqArr kI.params #[.sort (.param 0), .bvar 0] &&
  kI.indices.size == 1 &&
  KExpr.beqArr (kI.indices[0]?.getD #[]) #[.bvar 1] &&
  kI.level == .zero &&
  kI.ctors.size == 1 &&
  (kI.ctors[0]?.getD #[]).size == 1 &&
  (let kc := (kI.ctors[0]?.getD #[])[0]?.getD default
   kc.ordinary.isEmpty && kc.recursive.isEmpty &&
   KExpr.beqArr kc.targetIndices #[.bvar 0]) &&
  kI.auxSorts.isEmpty

/-- Canonical `KInductive` representing `Eq.block`. -/
def KEq.raw : KInductive where
  nlevels := 1
  params := #[.sort (.param 0), .bvar 0]
  indices := #[#[.bvar 1]]
  level := .zero
  ctors := #[#[{ ordinary := #[], recursive := #[], targetIndices := #[.bvar 0] }]]
  auxSorts := #[]

theorem KEq.isEq_sound {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {kI : KInductive} {I : Inductive ζ ι}
    (hden : KInductive.Denotes E η kI I) (his : KEq.isEq kI = true) :
    ∃ hι : ι = Eq.sig, hι ▸ I = Eq.block := by
  unfold KEq.isEq at his
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff_size_eq_zero] at his
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnlev, hparams⟩, hindSz⟩, hind0⟩, hlev⟩, hctorsSz⟩, hctors0Sz⟩, ⟨⟨hord0, hrec0⟩, htgt0⟩⟩, haux0⟩ := his
  have hparamsEq := KExpr.eq_of_beqArr hparams
  have h0i : 0 < kI.indices.size := by omega
  have h0c : 0 < kI.ctors.size := by omega
  have h0c0 : 0 < kI.ctors[0].size := by
    simpa [Array.getElem?_eq_getElem h0c] using (show 0 < (kI.ctors[0]?.getD #[]).size by omega)
  simp only [Array.getElem?_eq_getElem h0i, Option.getD_some] at hind0
  simp only [Array.getElem?_eq_getElem h0c, Option.getD_some,
    Array.getElem?_eq_getElem h0c0, Option.getD_some] at hctors0Sz hord0 hrec0 htgt0
  have hind0Eq := KExpr.eq_of_beqArr hind0
  have htgt0Eq := KExpr.eq_of_beqArr htgt0
  -- Establish `ι = Eq.sig`
  have hι_nlev : ι.nlevels = 1 := by rw [← hden.nlevelsEq, hnlev]
  have hι_npar : ι.nparams = 2 := by
    have := hden.params.size; rw [hparamsEq] at this; simpa using this.symm
  have hι_nsor : ι.nsorts = 1 := by rw [← hden.indicesSize, hindSz]
  have hι_nnest : ι.nnested = 0 := by rw [← hden.auxSize, haux0]
  have hι_nind : ∀ s : Fin ι.nsorts, ι.nindices s = 1 := fun s => by
    have hs0 : s.val = 0 := by omega
    have h1 := (hden.indices s).size
    have hget : kI.indices[s.val]'(hden.indicesSize.symm ▸ s.isLt) = #[.bvar 1] := by
      simpa [hs0] using hind0Eq
    rw [hget] at h1
    change 1 = ι.nparams + ι.nindices s - ι.nparams at h1
    omega
  have hι_nct : ∀ s : Fin ι.nsorts, ι.nctors s = 1 := fun s => by
    have hs0 : s.val = 0 := by omega
    have h1 := hden.ctorsRow s
    have hget : (kI.ctors[s.val]'(hden.ctorsSize.symm ▸ s.isLt)).size = 1 := by
      simpa [hs0] using hctors0Sz
    omega
  have hι_ct : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
      ι.ctors s c = ⟨0, 0, ![], ![]⟩ := fun s c => by
    have hs0 : s.val = 0 := by omega
    have hc0 : c.val = 0 := by have := hι_nct s; omega
    have hcd := hden.ctors s c
    have hnf : (ι.ctors s c).nfields = 0 := by
      have h1 := hcd.ordinarySize; simpa [hs0, hc0, hord0] using h1.symm
    have hnr : (ι.ctors s c).nrecFields = 0 := by
      have h1 := hcd.recursiveSize; simpa [hs0, hc0, hrec0] using h1.symm
    cases hcs : ι.ctors s c with
    | mk nf nr ar tgt =>
      simp only [hcs] at hnf hnr
      subst hnf; subst hnr
      congr 1 <;> funext i <;> exact i.elim0
  have hι : ι = Eq.sig := by
    cases ι with
    | mk nl np ns nn ni nc cts ani anc acts =>
      dsimp only at hι_nlev hι_npar hι_nsor hι_nnest hι_nind hι_nct hι_ct
      subst hι_nlev; subst hι_npar; subst hι_nsor; subst hι_nnest
      have hni : ni = Eq.sig.nindices := funext hι_nind
      have hnc : nc = Eq.sig.nctors := funext hι_nct
      have hani : ani = Eq.sig.auxNindices := funext fun a => a.elim0
      have hanc : anc = Eq.sig.auxNctors := funext fun a => a.elim0
      subst hni; subst hnc; subst hani; subst hanc
      unfold Eq.sig
      congr 1
      · funext s c; exact hι_ct s c
      · funext a; exact a.elim0
  subst hι
  refine ⟨rfl, ?_⟩
  cases I with
  | mk params indices level ctors auxSorts =>
    have hpEq : params = Eq.block.params := by
      cases params with
      | snoc p1 t1 =>
        cases p1 with
        | snoc p0 t0 =>
          cases p0 with
          | nil =>
            have hp0 := hden.params.entries 0 (by simp)
            have hp1 := hden.params.entries 1 (by simp)
            simp only [hparamsEq, Ctx.entry_snoc_self,
              Ctx.entry_snoc_of_lt _ _ _ _ (by omega : 0 < 1)] at hp0 hp1
            cases hp0 with | sort hrl =>
            cases hrl with | param =>
            cases hp1 with | bvar =>
            rfl
    have hiEq : indices = Eq.block.indices := by
      funext s
      have hs0 : s = 0 := Fin.ext (by simp at s; omega)
      subst hs0
      have hi0 := (hden.indices 0).entries 0 (by simp)
      cases hidx0 : indices 0 with
      | snoc i0 t2 =>
        cases i0 with
        | nil =>
          dsimp only at hi0
          rw [hidx0] at hi0
          simp only [Fin.val_zero, hind0Eq, Ctx.entry_snoc_self] at hi0
          cases hi0 with | bvar =>
          rfl
        | snoc i1 _ =>
          have := i1.le; omega
    have hlEq : level = (Eq.block (ζ := ζ)).level := by
      obtain ⟨rl, hrl, heq⟩ := hden.level
      rw [hlev] at hrl
      cases hrl
      exact heq.symm
    have hcEq : ctors = Eq.block.ctors := by
      funext s c
      have hs0 : s = 0 := Fin.ext (by have := s.isLt; simp at this; omega)
      subst hs0
      have hc0 : c = 0 := Fin.ext (by have := c.isLt; have := hι_nct 0; simp)
      subst hc0
      cases hcs : ctors 0 0 with
      | mk ord rec tgt =>
        have hcd := hden.ctors 0 0
        dsimp only at hcd
        rw [hcs] at hcd
        congr 1
        · funext f; exact f.elim0
        · funext f; exact f.elim0
        · funext i
          have hi0 : i = 0 := Fin.ext (by have := i.isLt; have := hι_nind 0; simp)
          subst hi0
          have ht0 := hcd.targetIndices 0
          simp only [Fin.val_zero, htgt0Eq] at ht0
          generalize ht : tgt 0 = t at ht0 ⊢
          cases ht0; rfl
    have haEq : auxSorts = Eq.block.auxSorts := by
      funext a; exact a.elim0
    simp [Eq.block, hpEq, hiEq, hlEq, hcEq, haEq]

/-! ### Stage 2: Checking telescopes, constructors, and inductive blocks -/

/-- Check a telescope `tele` of types in `kE` over an already-checked context `vctx`
with fresh variable values `vs` (snoc-list, newest first), threading a memoisation `Store`.
If `levelBound? = some lv`, also enforces `imax u lv ≤ lv` (`Inductive.LevelOK`).
Returns the extended snoc-list of fresh variable values and extended `VCtx`. -/
def checkKTeleTypesM (kE : KEnv) (ka : KAccel) (ℓ fuel : Nat) (levelBound? : Option FLevel)
    (vs : List Val) (vctx : VCtx) (tele : Array KExpr) : StoreM (List Val × VCtx) :=
  let rec go (i : Nat) (curVs : List Val) (curCtx : VCtx) (st : Store) :
      Except Bool ((List Val × VCtx) × Store) :=
    if h : i < tele.size then
      let ρ := VEnv.mk (FLevel.params ℓ) curVs
      match inferM kE ka ℓ fuel curCtx tele[i] ρ st with
      | .error hf => .error hf
      | .ok (ty, st1) =>
        match whnfM kE ka ℓ fuel true curCtx ty st1 with
        | .error hf => .error hf
        | .ok (wty, st2) =>
          match wty with
          | .sort u =>
            let lvOk := match levelBound? with
              | some lv => kLevelLe ℓ (.imax u lv) lv
              | none => true
            if lvOk then
              match evalM kE ka ℓ fuel tele[i] ρ st2 with
              | .error hf => .error hf
              | .ok (vty, st3) =>
                go (i + 1) (Val.neutral (.var curCtx.size) List.nil :: curVs) (curCtx.push vty) st3
            else .error false
          | _ => .error false
    else .ok ((curVs, curCtx), st)
  termination_by tele.size - i
  go 0 vs vctx

/-- Check ordinary fields `ords` of a primary constructor, threading a memoisation `Store`
and returning the extended snoc-list of fresh variable values (`ps ++ ords`) and `VCtx`. -/
def checkKOrdFieldsM (kE : KEnv) (ka : KAccel) (kI : KInductive) (fuel : Nat) (requireSmall : Bool)
    (psVs : List Val) (psCtx : VCtx) (ords : Array KField) : StoreM (List Val × VCtx) :=
  let rec go (f : Nat) (curVs : List Val) (curCtx : VCtx) (st : Store) :
      Except Bool ((List Val × VCtx) × Store) :=
    if h : f < ords.size then
      let kf := ords[f]
      let ρ := VEnv.mk (FLevel.params kI.nlevels) curVs
      if checkLevelValid kI.nlevels kf.level then
        match inferM kE ka kI.nlevels fuel curCtx kf.type ρ st with
        | .error hf => .error hf
        | .ok (t, st1) =>
          let (eqOk, st2) := convM kE ka kI.nlevels fuel curCtx t (.sort kf.level) st1
          if eqOk then
            if !requireSmall || kLevelLe kI.nlevels (.imax kf.level kI.level) kI.level then
              match evalM kE ka kI.nlevels fuel kf.type ρ st2 with
              | .error hf => .error hf
              | .ok (vty, st3) =>
                go (f + 1) (Val.neutral (.var curCtx.size) List.nil :: curVs) (curCtx.push vty) st3
            else .error false
          else .error st2.hitFuel
      else .error false
    else .ok ((curVs, curCtx), st)
  termination_by ords.size - f
  go 0 psVs psCtx

/-- Simple `StoreM` loop over `0 .. n-1`, threading the memoisation `Store`. -/
def allMStore (n : Nat) (f : Nat → StoreM Unit) : StoreM Unit :=
  let rec go (i : Nat) (st : Store) : Except Bool (Unit × Store) :=
    if i < n then
      match f i st with
      | .ok ((), st') => go (i + 1) st'
      | .error hf => .error hf
    else .ok ((), st)
  termination_by n - i
  go 0

theorem allMStore_inv {Inv : Store → Prop} {n : Nat} {f : Nat → StoreM Unit} {st st' : Store}
    (hInv : Inv st)
    (hf : ∀ i s₁ s₂, i < n → Inv s₁ → f i s₁ = .ok ((), s₂) → Inv s₂)
    (h : allMStore n f st = .ok ((), st')) :
    Inv st' := by
  have hgo : ∀ i st₁, Inv st₁ → allMStore.go n f i st₁ = .ok ((), st') → Inv st' := by
    intro i
    induction hrem : n - i generalizing i with
    | zero =>
      intro st₁ hi hcall
      unfold allMStore.go at hcall
      have hge : ¬(i < n) := by omega
      simp only [hge, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hcall
      exact hcall.2 ▸ hi
    | succ d ih =>
      intro st₁ hi hcall
      unfold allMStore.go at hcall
      have hilt : i < n := by omega
      simp only [hilt, ↓reduceIte] at hcall
      cases hfi : f i st₁ with
      | error _ => rw [hfi] at hcall; cases hcall
      | «ok» p =>
        obtain ⟨⟨⟩, st₂⟩ := p
        rw [hfi] at hcall
        exact ih (i + 1) (by omega) st₂ (hf i st₁ st₂ hilt hi hfi) hcall
  exact hgo 0 st hInv h

theorem allMStore_eq_some {Inv : Store → Prop} {n : Nat} {f : Nat → StoreM Unit} {st st' : Store}
    (hInv : Inv st)
    (hf : ∀ i s₁ s₂, i < n → Inv s₁ → f i s₁ = .ok ((), s₂) → Inv s₂)
    (h : allMStore n f st = .ok ((), st')) :
    Inv st' ∧ ∀ i < n, ∃ s₁ s₂, Inv s₁ ∧ Inv s₂ ∧ f i s₁ = .ok ((), s₂) := by
  have hgo : ∀ i st₁, Inv st₁ → allMStore.go n f i st₁ = .ok ((), st') →
      Inv st' ∧ ∀ j, i ≤ j → j < n → ∃ s₁ s₂, Inv s₁ ∧ Inv s₂ ∧ f j s₁ = .ok ((), s₂) := by
    intro i
    induction hrem : n - i generalizing i with
    | zero =>
      intro st₁ hi hcall
      unfold allMStore.go at hcall
      have hge : ¬(i < n) := by omega
      simp only [hge, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hcall
      exact ⟨hcall.2 ▸ hi, fun j hij hj => by omega⟩
    | succ d ih =>
      intro st₁ hi hcall
      unfold allMStore.go at hcall
      have hilt : i < n := by omega
      simp only [hilt, ↓reduceIte] at hcall
      cases hfi : f i st₁ with
      | error _ => rw [hfi] at hcall; cases hcall
      | «ok» p =>
        obtain ⟨⟨⟩, st₂⟩ := p
        rw [hfi] at hcall
        have hi₂ := hf i st₁ st₂ hilt hi hfi
        obtain ⟨hi', hrest⟩ := ih (i + 1) (by omega) st₂ hi₂ hcall
        refine ⟨hi', fun j hij hj => ?_⟩
        by_cases hji : j = i
        · subst hji; exact ⟨st₁, st₂, hi, hi₂, hfi⟩
        · exact hrest j (by omega) hj
  obtain ⟨hi', hall⟩ := hgo 0 st hInv h
  exact ⟨hi', fun i hi => hall i (Nat.zero_le i) hi⟩

/-- Simple monadic loop over `0 .. n-1`, avoiding `ForIn`/`Std.Range` proof overhead. -/
def allM (n : Nat) (f : Nat → Option Unit) : Option Unit :=
  let rec go (i : Nat) : Option Unit :=
    if i < n then do
      f i
      go (i + 1)
    else some ()
  termination_by n - i
  go 0

theorem allM_eq_some {n : Nat} {f : Nat → Option Unit} (h : allM n f = some ()) :
    ∀ i < n, f i = some () := by
  have hgo : ∀ i, allM.go n f i = some () → ∀ j, i ≤ j → j < n → f j = some () := by
    intro i
    induction hrem : n - i generalizing i with
    | zero => intro _ j hij hj; omega
    | succ d ih =>
      intro hcall j hij hj
      unfold allM.go at hcall
      have hi : i < n := by omega
      simp only [hi, ↓reduceIte, Bind.bind] at hcall
      cases hfi : f i with
      | none => rw [hfi] at hcall; cases hcall
      | some u =>
        cases u
        rw [hfi, Option.bind_some] at hcall
        by_cases hji : j = i
        · subst hji; exact hfi
        · exact ih (i + 1) (by omega) hcall j (by omega) hj
  intro i hi
  exact hgo 0 h i (Nat.zero_le i) hi

/-- Build the `KExpr` telescope of an auxiliary constructor's public fields
(`ordinary ++ recursive`) instantiated at `auxLevels`, `auxParams` in context `I.params`. -/
def buildAuxFieldTele (kE : KEnv) (kaux : KAuxSort) (c : Nat) : Option (Array KExpr) := do
  let some (.inductive kIa) := kE[kaux.containerPos]? | none
  let cs ← kIa.ctors[kaux.sort]?
  let kc ← cs[c]?
  let ordTele := Array.ofFn fun f : Fin kc.ordinary.size =>
    let kf := kc.ordinary[f]
    let args := kaux.params.map (·.lift 0 f.val) ++
      Array.ofFn (fun q : Fin f.val => KExpr.bvar (f.val - 1 - q.val))
    kf.type.instSubst kaux.levels args 0
  let recTele := Array.ofFn fun r : Fin kc.recursive.size =>
    let krf := kc.recursive[r]
    let rfExpr := kRecFieldTypeExpr kaux.containerPos kIa kc.ordinary.size krf
    let shift := kc.ordinary.size + r.val
    let args := kaux.params.map (·.lift 0 shift) ++
      Array.ofFn (fun q : Fin kc.ordinary.size => KExpr.bvar (shift - 1 - q.val))
    rfExpr.instSubst kaux.levels args 0
  pure (ordTele ++ recTele)

/-- Wrap a codomain `body` in Π-binders from a telescope `tele`. -/
def mkPiFromTele (tele : Array KExpr) (body : KExpr) : KExpr :=
  tele.foldr KExpr.forallE body

/-- Build the `KExpr` for `sortType` of `kI` at `selfPos := kE.size` for target sort `target`
in a context extending `I.params` by `extraVars` variables, with index expressions `idxExprs`. -/
def buildSortTypeExpr (kE : KEnv) (kI : KInductive) (target : Sum Nat Nat)
    (extraVars : Nat) (idxExprs : Array KExpr) : Option KExpr :=
  let selfPos := kE.size
  let nparams := kI.params.size
  let paramVars := Array.ofFn fun p : Fin nparams => KExpr.bvar (nparams + extraVars - 1 - p.val)
  match target with
  | .inl s₀ =>
    some (.ind selfPos s₀ (FLevel.params kI.nlevels) paramVars idxExprs)
  | .inr a => do
    let kaux ← kI.auxSorts[a]?
    let auxPs := kaux.params.map (·.lift 0 extraVars)
    some (.ind kaux.containerPos kaux.sort kaux.levels auxPs idxExprs)

/-- Build the `KExpr` index telescope for target sort `target` (`inl s₀` or `inr a`)
with its level args and prefix param args at depth `nparams + extraVars`. -/
def getTargetIndexSpec (kE : KEnv) (kI : KInductive) (target : Sum Nat Nat) (extraVars : Nat) :
    Option (Array FLevel × Array KExpr × Array KExpr) :=
  let nparams := kI.params.size
  let paramVars := Array.ofFn fun p : Fin nparams => KExpr.bvar (nparams + extraVars - 1 - p.val)
  match target with
  | .inl s₀ => do
    let idxTele ← kI.indices[s₀]?
    pure (FLevel.params kI.nlevels, paramVars, idxTele)
  | .inr a => do
    let kaux ← kI.auxSorts[a]?
    let some (.inductive kIa) := kE[kaux.containerPos]? | none
    let idxTele ← kIa.indices[kaux.sort]?
    let auxPs := kaux.params.map (·.lift 0 extraVars)
    pure (kaux.levels, auxPs, idxTele)

/-- Exhaustion-aware ordinary inductive checker returning `.error true` on fuel exhaustion
and `.error false` on definite rejection. -/
def checkOrdinaryInductiveRes (fuel : Nat) (kE : KEnv) (kI : KInductive) (ka : KAccel := {}) :
    Except Bool Unit :=
  ((do
    StoreM.guard (kI.auxSorts.isEmpty)
    StoreM.guard (checkLevelValid kI.nlevels kI.level)
    StoreM.guard (kI.indices.size == kI.ctors.size)
    let fls := FLevel.params kI.nlevels
    -- (M1) params
    let (psVs, psCtx) ← checkKTeleTypesM kE ka kI.nlevels fuel none List.nil VCtx.empty kI.params
    -- (M2) indices
    allMStore kI.indices.size fun s => do
      let idxTele ← StoreM.ofOption kI.indices[s]?
      let _ ← checkKTeleTypesM kE ka kI.nlevels fuel none psVs psCtx idxTele
      pure ()
    -- (M3), (M4a), (M4b), (M5) ctors
    allMStore kI.ctors.size fun s => do
      let cs ← StoreM.ofOption kI.ctors[s]?
      let idxTeleS ← StoreM.ofOption kI.indices[s]?
      allMStore cs.size fun c => do
        let kc ← StoreM.ofOption cs[c]?
        -- (M3) ordinary fields with `LevelOK`
        let (ordVs, ordCtx) ← checkKOrdFieldsM kE ka kI fuel true psVs psCtx kc.ordinary
        -- (M5) target indices in `kE`
        let _ ← checkTeleStore
          (inferM kE ka kI.nlevels fuel ordCtx · (VEnv.mk fls ordVs))
          (evalM kE ka kI.nlevels fuel · (VEnv.mk fls ordVs))
          (evalM kE ka kI.nlevels fuel)
          (convM kE ka kI.nlevels fuel ordCtx)
          fls psVs idxTeleS kc.targetIndices
        -- (M4) recursive fields (ordinary: target = .inl s₁, tele with `LevelOK`, indices in `kE`)
        allMStore kc.recursive.size fun r => do
          let krf ← StoreM.ofOption kc.recursive[r]?
          match krf.target with
          | Sum.inl s₁ => do
            let idxTele1 ← StoreM.ofOption kI.indices[s₁]?
            let (rfVs, rfCtx) ← checkKTeleTypesM kE ka kI.nlevels fuel (some kI.level) ordVs ordCtx krf.tele
            let _ ← checkTeleStore
              (inferM kE ka kI.nlevels fuel rfCtx · (VEnv.mk fls rfVs))
              (evalM kE ka kI.nlevels fuel · (VEnv.mk fls rfVs))
              (evalM kE ka kI.nlevels fuel)
              (convM kE ka kI.nlevels fuel rfCtx)
              fls psVs idxTele1 krf.indices
            pure ()
          | Sum.inr _ => StoreM.fail) Store.empty).map (fun _ => ())

/-- Check an ordinary (non-nested, small, predecessor-scoped) inductive block in `kE`,
threading a single memoisation `Store` across the entire block.
Guarantees BOTH `InductiveBlockWF E I` AND `I.SetSmall E` (`Entry.SetSupported`). -/
def checkOrdinaryInductive (fuel : Nat) (kE : KEnv) (kI : KInductive) (ka : KAccel := {}) : Bool :=
  (checkOrdinaryInductiveRes fuel kE kI ka).isOk

/-- Exhaustion-aware general inductive checker returning `.error true` on fuel exhaustion
and `.error false` on definite rejection. -/
def checkGeneralInductiveRes (fuel : Nat) (kE : KEnv) (kI : KInductive) (ka : KAccel := {}) :
    Except Bool Unit :=
  ((do
    StoreM.guard (checkLevelValid kI.nlevels kI.level)
    StoreM.guard (kI.indices.size == kI.ctors.size)
    let fls := FLevel.params kI.nlevels
    let selfPos := kE.size
    -- (M1) params
    let (psVs, psCtx) ← checkKTeleTypesM kE ka kI.nlevels fuel none List.nil VCtx.empty kI.params
    -- (M2) indices
    allMStore kI.indices.size fun s => do
      let idxTele ← StoreM.ofOption kI.indices[s]?
      let _ ← checkKTeleTypesM kE ka kI.nlevels fuel none psVs psCtx idxTele
      pure ()
    -- (M6)–(M8) auxiliary sorts (pure `NoRec` checks)
    StoreM.ofOption (allM kI.auxSorts.size fun a => do
      let kaux ← kI.auxSorts[a]?
      let some (.«inductive» kIa) := kE[kaux.containerPos]? | none
      let idxTeleA ← kIa.indices[kaux.sort]?
      let csA ← kIa.ctors[kaux.sort]?
      guard (kaux.nindices == idxTeleA.size)
      guard (kaux.ctors.size == csA.size)
      guard (kaux.levels.size == kIa.nlevels && checkLevelsValid kI.nlevels kaux.levels)
      guard (kaux.params.size == kIa.params.size)
      -- (M6) relevance domination
      if kaux.ctors.size > 0 then
        guard (kLevelLe kI.nlevels kI.level (.imax kI.level (kIa.level.inst kaux.levels)))
      -- (M7) aux params in `DefeqNoRec` + `NoSelfCtorRecr`
      guard (kaux.params.all (·.noSelfCtorRecr selfPos))
      guard (noRecCheckTeleArgs kE kI kI.nlevels fuel kI.params kaux.levels #[] kIa.params kaux.params)
      -- (M8) aux ctors
      allM kaux.ctors.size fun c => do
        let kac ← kaux.ctors[c]?
        let kcA ← csA[c]?
        guard (kac.ctorNfields == kcA.ordinary.size)
        guard (kac.ctorNrecFields == kcA.recursive.size)
        let nIhs := kac.ihFieldPos.size
        guard (kac.ihTarget.size == nIhs && kac.ihTele.size == nIhs && kac.ihIndices.size == nIhs)
        let auxFieldTele ← buildAuxFieldTele kE kaux c
        let ctxF := kI.params ++ auxFieldTele
        let nTotalFields := kac.ctorNfields + kac.ctorNrecFields
        allM nIhs fun f => do
          let j ← kac.ihFieldPos[f]?
          guard (j < nTotalFields)
          let tgt ← kac.ihTarget[f]?
          let ihTele ← kac.ihTele[f]?
          let ihIdx ← kac.ihIndices[f]?
          -- (M8a) ihTele in `DefeqNoRec` + `NoSelfCtorRecr`
          guard (ihTele.all (·.noSelfCtorRecr selfPos))
          guard (noRecCheckTele kE kI kI.nlevels fuel ctxF ihTele)
          -- (M8b) ihIndices in `DefeqNoRec` + `NoSelfCtorRecr`
          guard (ihIdx.all (·.noSelfCtorRecr selfPos))
          let (tLs, tPs, tIdxTele) ← getTargetIndexSpec kE kI tgt (nTotalFields + ihTele.size)
          guard (noRecCheckTeleArgs kE kI kI.nlevels fuel (ctxF ++ ihTele) tLs tPs tIdxTele ihIdx)
          -- (M8c) ihConv in `TypeEqNoRec`
          let fieldTy ← ctxLookupType ctxF (nTotalFields - 1 - j)
          let sortExpr ← buildSortTypeExpr kE kI tgt (nTotalFields + ihTele.size) ihIdx
          let rhsTy := mkPiFromTele ihTele sortExpr
          guard (noRecConvType kE kI kI.nlevels fuel ctxF fieldTy rhsTy)
          pure ())
    -- (M3), (M4a), (M4b), (M5) primary ctors
    allMStore kI.ctors.size fun s => do
      let cs ← StoreM.ofOption kI.ctors[s]?
      let idxTeleS ← StoreM.ofOption kI.indices[s]?
      allMStore cs.size fun c => do
        let kc ← StoreM.ofOption cs[c]?
        -- (M3) ordinary fields with `LevelOK`
        let (ordVs, ordCtx) ← checkKOrdFieldsM kE ka kI fuel true psVs psCtx kc.ordinary
        let nfields := kc.ordinary.size
        let ordTele := kc.ordinary.map KField.type
        -- (M5) target indices in `kE`
        let _ ← checkTeleStore
          (inferM kE ka kI.nlevels fuel ordCtx · (VEnv.mk fls ordVs))
          (evalM kE ka kI.nlevels fuel · (VEnv.mk fls ordVs))
          (evalM kE ka kI.nlevels fuel)
          (convM kE ka kI.nlevels fuel ordCtx)
          fls psVs idxTeleS kc.targetIndices
        -- (M4a) rf.tele in `kE` with `LevelOK` + (M4b) rf.indices in `DefeqNoRec`
        allMStore kc.recursive.size fun r => do
          let krf ← StoreM.ofOption kc.recursive[r]?
          let _ ← checkKTeleTypesM kE ka kI.nlevels fuel (some kI.level) ordVs ordCtx krf.tele
          StoreM.guard (krf.indices.all (·.noSelfCtorRecr selfPos))
          let (tLs, tPs, tIdxTele) ← StoreM.ofOption (getTargetIndexSpec kE kI krf.target (nfields + krf.tele.size))
          StoreM.guard (noRecCheckTeleArgs kE kI kI.nlevels fuel (kI.params ++ ordTele ++ krf.tele) tLs tPs tIdxTele krf.indices)
          pure ()) Store.empty).map (fun _ => ())

/-- Check a general (possibly nested or self-indexed) inductive block in `kE` against `(M1)`–`(M8)`.
Uses the memoised value checker (sharing one `Store` across the block) for predecessor-scoped parts
`(M1)`–`(M3)`, `(M4a)`, `(M5)` and the `NoRec` family-only checker for `(M4b)`, `(M7)`, `(M8)`. -/
def checkGeneralInductive (fuel : Nat) (kE : KEnv) (kI : KInductive) (ka : KAccel := {}) : Bool :=
  (checkGeneralInductiveRes fuel kE kI ka).isOk

/-! ### Nested inductive consistency admission (`ideas/nested-inductive-consistency.md`) -/

mutual
/-- Check that `pAtom` holds on every node of an expression, tracking binder depth. -/
def kExprAll (pAtom : Nat → KExpr → Bool) (depth : Nat) : KExpr → Bool
  | e@(.bvar _) | e@(.sort _) | e@(.const _ _) | e@(.head _) => pAtom depth e
  | e@(.ind _ _ _ ps is) => pAtom depth e && kExprArrAll pAtom depth ps && kExprArrAll pAtom depth is
  | e@(.ctor _ _ _ _ ps fds recFds) =>
    pAtom depth e && kExprArrAll pAtom depth ps && kExprArrAll pAtom depth fds &&
      kExprArrAll pAtom depth recFds
  | e@(.recr _ _ _ _ ps ms mins is maj) =>
    pAtom depth e && kExprArrAll pAtom depth ps && kExprArrAll pAtom depth ms &&
      kExprArrAll pAtom depth mins && kExprArrAll pAtom depth is && kExprAll pAtom depth maj
  | e@(.quot _ _ α r) => pAtom depth e && kExprAll pAtom depth α && kExprAll pAtom depth r
  | e@(.quotMk _ _ α r a) =>
    pAtom depth e && kExprAll pAtom depth α && kExprAll pAtom depth r && kExprAll pAtom depth a
  | e@(.quotLift _ _ _ α r β f h a) =>
    pAtom depth e && kExprAll pAtom depth α && kExprAll pAtom depth r &&
      kExprAll pAtom depth β && kExprAll pAtom depth f && kExprAll pAtom depth h &&
      kExprAll pAtom depth a
  | e@(.quotInd _ _ α r β f a) =>
    pAtom depth e && kExprAll pAtom depth α && kExprAll pAtom depth r &&
      kExprAll pAtom depth β && kExprAll pAtom depth f && kExprAll pAtom depth a
  | e@(.natLit _ _) | e@(.strLit _ _) => pAtom depth e
  | e@(.proj _ _ _ _ x) => pAtom depth e && kExprAll pAtom depth x
  | e@(.app f a) => pAtom depth e && kExprAll pAtom depth f && kExprAll pAtom depth a
  | e@(.lam t b) | e@(.forallE t b) =>
    pAtom depth e && kExprAll pAtom depth t && kExprAll pAtom (depth + 1) b
  | e@(.letE t v b) =>
    pAtom depth e && kExprAll pAtom depth t && kExprAll pAtom depth v &&
      kExprAll pAtom (depth + 1) b

def kExprListAll (pAtom : Nat → KExpr → Bool) (depth : Nat) : List KExpr → Bool
  | List.nil => true
  | x :: xs => kExprAll pAtom depth x && kExprListAll pAtom depth xs

def kExprArrAll (pAtom : Nat → KExpr → Bool) (depth : Nat) (xs : Array KExpr) : Bool :=
  kExprListAll pAtom depth xs.toList
end

def kExprNoOccAtom (pos : Nat) (_ : Nat) : KExpr → Bool
  | .head kh => kh.pos != pos
  | .ind p _ _ _ _ | .ctor p _ _ _ _ _ _ | .recr p _ _ _ _ _ _ _ _ => p != pos
  | .natLit np _ => np != pos
  | .strLit sp _ =>
    sp.natPos != pos && sp.listPos != pos && sp.charPos != pos &&
      sp.charOfNatPos != pos && sp.stringOfListPos != pos
  | .proj pu p _ _ _ => pu != pos && p != pos
  | _ => true

/-- Check that `pos` does not occur anywhere inside an expression. -/
def kExprNoOcc (pos : Nat) (e : KExpr) : Bool :=
  kExprAll (kExprNoOccAtom pos) 0 e

def kExprArrNoOcc (pos : Nat) (xs : Array KExpr) : Bool :=
  kExprArrAll (kExprNoOccAtom pos) 0 xs

/-- Check that no free de Bruijn variable at cutoff `depth` satisfies `forbidden (idx - depth)`. -/
def kExprAvoidsBVars (forbidden : Nat → Bool) (depth : Nat) (e : KExpr) : Bool :=
  kExprAll (fun d => fun
    | .bvar idx => if idx < d then true else !forbidden (idx - d)
    | _ => true) depth e

/-- Check that `e` at depth `nparams + nfields + dDepth` does not reference any earlier
ordinary field position `q ∈ childFields` (which sits at `bvar (dDepth + (nfields - 1 - q))`). -/
def kExprAvoidsFields (childFields : List Nat) (nfields dDepth : Nat) (e : KExpr) : Bool :=
  kExprAvoidsBVars (fun idx => childFields.any fun q => idx == nfields - 1 - q) dDepth e

mutual
/-- Lower all free `bvar`s above `depth` by `shift`, failing if any `bvar` falls in `[depth, depth + shift)`. -/
def kExprLower (shift : Nat) (depth : Nat) : KExpr → Option KExpr
  | .bvar idx =>
    if idx < depth then some (.bvar idx)
    else if idx < depth + shift then none
    else some (.bvar (idx - shift))
  | .sort fl => some (.sort fl)
  | .const p ls => some (.const p ls)
  | .head kh => some (.head kh)
  | .ind p s ls ps is => do
    let ps' ← kExprArrLower shift depth ps
    let is' ← kExprArrLower shift depth is
    some (.ind p s ls ps' is')
  | .ctor p s c ls ps fds recFds => do
    let ps' ← kExprArrLower shift depth ps
    let fds' ← kExprArrLower shift depth fds
    let recFds' ← kExprArrLower shift depth recFds
    some (.ctor p s c ls ps' fds' recFds')
  | .recr p s ls l ps ms mins is maj => do
    let ps' ← kExprArrLower shift depth ps
    let ms' ← kExprArrLower shift depth ms
    let mins' ← kExprArrLower shift depth mins
    let is' ← kExprArrLower shift depth is
    let maj' ← kExprLower shift depth maj
    some (.recr p s ls l ps' ms' mins' is' maj')
  | .quot p l α r => do
    let α' ← kExprLower shift depth α
    let r' ← kExprLower shift depth r
    some (.quot p l α' r')
  | .quotMk p l α r a => do
    let α' ← kExprLower shift depth α
    let r' ← kExprLower shift depth r
    let a' ← kExprLower shift depth a
    some (.quotMk p l α' r' a')
  | .quotLift p l1 l2 α r β f h a => do
    let α' ← kExprLower shift depth α
    let r' ← kExprLower shift depth r
    let β' ← kExprLower shift depth β
    let f' ← kExprLower shift depth f
    let h' ← kExprLower shift depth h
    let a' ← kExprLower shift depth a
    some (.quotLift p l1 l2 α' r' β' f' h' a')
  | .quotInd p l α r β f a => do
    let α' ← kExprLower shift depth α
    let r' ← kExprLower shift depth r
    let β' ← kExprLower shift depth β
    let f' ← kExprLower shift depth f
    let a' ← kExprLower shift depth a
    some (.quotInd p l α' r' β' f' a')
  | .natLit np n => some (.natLit np n)
  | .strLit sp s => some (.strLit sp s)
  | .proj pu p s fi e => do
    let e' ← kExprLower shift depth e
    some (.proj pu p s fi e')
  | .app f a => do
    let f' ← kExprLower shift depth f
    let a' ← kExprLower shift depth a
    some (.app f' a')
  | .lam t b => do
    let t' ← kExprLower shift depth t
    let b' ← kExprLower shift (depth + 1) b
    some (.lam t' b')
  | .forallE t b => do
    let t' ← kExprLower shift depth t
    let b' ← kExprLower shift (depth + 1) b
    some (.forallE t' b')
  | .letE t v b => do
    let t' ← kExprLower shift depth t
    let v' ← kExprLower shift depth v
    let b' ← kExprLower shift (depth + 1) b
    some (.letE t' v' b')

def kExprListLower (shift : Nat) (depth : Nat) : List KExpr → Option (List KExpr)
  | List.nil => some List.nil
  | x :: xs => do
    let x' ← kExprLower shift depth x
    let xs' ← kExprListLower shift depth xs
    some (x' :: xs')

def kExprArrLower (shift : Nat) (depth : Nat) (xs : Array KExpr) : Option (Array KExpr) :=
  (kExprListLower shift depth xs.toList).map List.toArray
end

theorem array_sizeOf_toList_lt {α : Type} [SizeOf α] (a : Array α) :
    sizeOf a.toList < sizeOf a := by
  cases a; simp

/-- Re-saturate a `.head (.ind pos s fls)` spine into `KExpr.ind pos s fls ps is` using `kE'`. -/
def saturateIndHeadInEnv (kE' : KEnv) (pos s : Nat) (fls : Array FLevel) (args' : Array KExpr) : KExpr :=
  match kE'[pos]? with
  | some (.inductive kI) =>
    match kI.indices[s]? with
    | some idxs =>
      let np := kI.params.size
      let ni := idxs.size
      if np + ni ≤ args'.size then
        (args'.extract (np + ni) args'.size).foldl KExpr.app
          (.ind pos s fls (args'.extract 0 np) (args'.extract np (np + ni)))
      else args'.foldl KExpr.app (.head (.ind pos s fls))
    | none => args'.foldl KExpr.app (.head (.ind pos s fls))
  | _ => args'.foldl KExpr.app (.head (.ind pos s fls))

mutual
/-- Total re-saturation of all `.head (.ind pos s fls)` applications back into `KExpr.ind` nodes
after `quoteM` readback in `kExprWhnf`. -/
def saturateIndsInEnv (kE' : KEnv) (e : KExpr) : KExpr :=
  match e with
  | .app f a =>
    saturateAppInEnv kE' f (saturateIndsInEnv kE' a :: List.nil)
  | .head (.ind pos s fls) =>
    saturateIndHeadInEnv kE' pos s fls #[]
  | .ind p s ls ps is =>
    have := array_sizeOf_toList_lt ps
    have := array_sizeOf_toList_lt is
    .ind p s ls (saturateIndsInEnvList kE' ps.toList).toArray (saturateIndsInEnvList kE' is.toList).toArray
  | .ctor p s c ls ps fds recFds =>
    have := array_sizeOf_toList_lt ps
    have := array_sizeOf_toList_lt fds
    have := array_sizeOf_toList_lt recFds
    .ctor p s c ls (saturateIndsInEnvList kE' ps.toList).toArray
      (saturateIndsInEnvList kE' fds.toList).toArray (saturateIndsInEnvList kE' recFds.toList).toArray
  | .recr p s ls l ps ms mins is maj =>
    have := array_sizeOf_toList_lt ps
    have := array_sizeOf_toList_lt ms
    have := array_sizeOf_toList_lt mins
    have := array_sizeOf_toList_lt is
    .recr p s ls l (saturateIndsInEnvList kE' ps.toList).toArray
      (saturateIndsInEnvList kE' ms.toList).toArray (saturateIndsInEnvList kE' mins.toList).toArray
      (saturateIndsInEnvList kE' is.toList).toArray (saturateIndsInEnv kE' maj)
  | .quot p l α r => .quot p l (saturateIndsInEnv kE' α) (saturateIndsInEnv kE' r)
  | .quotMk p l α r a =>
    .quotMk p l (saturateIndsInEnv kE' α) (saturateIndsInEnv kE' r) (saturateIndsInEnv kE' a)
  | .quotLift p l1 l2 α r β f h a =>
    .quotLift p l1 l2 (saturateIndsInEnv kE' α) (saturateIndsInEnv kE' r) (saturateIndsInEnv kE' β)
      (saturateIndsInEnv kE' f) (saturateIndsInEnv kE' h) (saturateIndsInEnv kE' a)
  | .quotInd p l α r β f a =>
    .quotInd p l (saturateIndsInEnv kE' α) (saturateIndsInEnv kE' r) (saturateIndsInEnv kE' β)
      (saturateIndsInEnv kE' f) (saturateIndsInEnv kE' a)
  | .proj pu p s fi e => .proj pu p s fi (saturateIndsInEnv kE' e)
  | .lam t b => .lam (saturateIndsInEnv kE' t) (saturateIndsInEnv kE' b)
  | .forallE t b => .forallE (saturateIndsInEnv kE' t) (saturateIndsInEnv kE' b)
  | .letE t v b => .letE (saturateIndsInEnv kE' t) (saturateIndsInEnv kE' v) (saturateIndsInEnv kE' b)
  | e => e
termination_by 2 * sizeOf e

def saturateAppInEnv (kE' : KEnv) (e : KExpr) (args : List KExpr) : KExpr :=
  match e with
  | .app f a =>
    saturateAppInEnv kE' f (saturateIndsInEnv kE' a :: args)
  | .head (.ind pos s fls) =>
    saturateIndHeadInEnv kE' pos s fls args.toArray
  | h =>
    args.foldl KExpr.app (saturateIndsInEnv kE' h)
termination_by 2 * sizeOf e + 1

def saturateIndsInEnvList (kE' : KEnv) (es : List KExpr) : List KExpr :=
  match es with
  | List.nil => List.nil
  | x :: xs => saturateIndsInEnv kE' x :: saturateIndsInEnvList kE' xs
termination_by 2 * sizeOf es
end

/-- Main-reducer weak-head normalization at scope `(ℓ, depth)` in `kE.push (.inductive kI)` using
the proved value kernel (`evalM`, `whnfM`, `quoteM`) with full β/δ/ζ/ι/proj/quot reduction,
followed by `.ind`-head re-saturation. Falls back to `e` on fuel exhaustion. -/
def kExprWhnf (kE : KEnv) (kI : KInductive) (ka : KAccel) (ℓ depth fuel : Nat) (e : KExpr) : KExpr :=
  let kE' := kE.push (.inductive kI)
  let vctx : VCtx := (List.range depth).foldl (fun c _ => c.push (.sort .zero)) VCtx.empty
  let ρ : VEnv := VEnv.mk (FLevel.params ℓ) ((List.range depth).reverse.map fun i => .neutral (.var i) List.nil)
  match evalM kE' ka ℓ fuel e ρ Store.empty with
  | .error _ => e
  | .ok (v, st1) =>
    match whnfM kE' ka ℓ fuel true vctx v st1 with
    | .error _ => e
    | .ok (w, st2) =>
      match quoteM kE' ka ℓ fuel vctx w st2 with
      | .error _ => e
      | .ok (q, _) => saturateIndsInEnv kE' q

/-- Fuel-free main-reducer WHNF relation on `KExpr` at scope `(ℓ, depth)` in `kE.push (.inductive kI)`. -/
def KExprWhnfRed (kE : KEnv) (kI : KInductive) (ka : KAccel) (ℓ depth : Nat) (e e' : KExpr) : Prop :=
  ∃ fuel : Nat, kExprWhnf kE kI ka ℓ depth fuel e = e'

theorem kExprWhnf_sound {kE : KEnv} {kI : KInductive} {ka : KAccel} {ℓ depth fuel : Nat} {e : KExpr} :
    KExprWhnfRed kE kI ka ℓ depth e (kExprWhnf kE kI ka ℓ depth fuel e) :=
  ⟨fuel, rfl⟩

/-- A specialized earlier container sort in a finite positive public presentation of `kI`
(where `levels` live in `kI.nlevels` and `params` live in `kI.params`). -/
structure PosState where
  cPos : Nat
  sort : Nat
  levels : Array FLevel
  params : Array KExpr

instance : BEq PosState where
  beq s₁ s₂ := s₁.cPos == s₂.cPos && s₁.sort == s₂.sort &&
    s₁.levels == s₂.levels && s₁.params == s₂.params

instance : LawfulBEq PosState where
  eq_of_beq {a b} h := by
    change (a.cPos == b.cPos && a.sort == b.sort && a.levels == b.levels && a.params == b.params) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    cases a; cases b; dsimp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
  rfl {a} := by
    change (a.cPos == a.cPos && a.sort == a.sort && a.levels == a.levels && a.params == a.params) = true
    simp

/-- Fuel-free strict positivity predicate on a specialized ordinary field type `ty`
at field position `f` under `dDepth` Π-binders, given earlier positive child positions
`childFields` and closed state set `S`. -/
inductive PosFieldType (kE : KEnv) (kI : KInductive) (ka : KAccel) (S : List PosState)
    (f : Nat) (childFields : List Nat) : (dDepth : Nat) → KExpr → Prop where
  | forallE {dDepth : Nat} {ty dom dom' body : KExpr} :
      KExprWhnfRed kE kI ka kI.nlevels (kI.params.size + f + dDepth) ty (.forallE dom body) →
      KExprWhnfRed kE kI ka kI.nlevels (kI.params.size + f + dDepth) dom dom' →
      kExprNoOcc kE.size dom' = true →
      kExprAvoidsFields childFields f dDepth dom' = true →
      PosFieldType kE kI ka S f childFields (dDepth + 1) body →
      PosFieldType kE kI ka S f childFields dDepth ty
  | selfInd {dDepth s' : Nat} {ty : KExpr} {ls' : Array FLevel} {ps' is' : Array KExpr} :
      KExprWhnfRed kE kI ka kI.nlevels (kI.params.size + f + dDepth) ty (.ind kE.size s' ls' ps' is') →
      s' < kI.indices.size →
      ls' = FLevel.params kI.nlevels →
      ps' = Array.ofFn (fun q : Fin kI.params.size => .bvar (kI.params.size + f + dDepth - 1 - q.val)) →
      kExprArrNoOcc kE.size is' = true →
      is'.all (kExprAvoidsFields childFields f dDepth) = true →
      PosFieldType kE kI ka S f childFields dDepth ty
  | containerInd {dDepth p s' : Nat} {ty : KExpr} {ls' : Array FLevel} {ps' psBase is' : Array KExpr} :
      KExprWhnfRed kE kI ka kI.nlevels (kI.params.size + f + dDepth) ty (.ind p s' ls' ps' is') →
      p < kE.size →
      kExprArrNoOcc kE.size is' = true →
      is'.all (kExprAvoidsFields childFields f dDepth) = true →
      kExprArrLower (f + dDepth) 0 ps' = some psBase →
      ⟨p, s', ls', psBase⟩ ∈ S →
      PosFieldType kE kI ka S f childFields dDepth ty

/-- Validity of a single state `st` inside a closed positive public presentation graph `S` for `(kE, kI)`. -/
def PosStateValid (kE : KEnv) (kI : KInductive) (ka : KAccel) (S : List PosState) (st : PosState) : Prop :=
  ∃ (kIa : KInductive) (hlt : st.cPos < kE.size),
    kE[st.cPos] = .«inductive» kIa ∧
    st.levels.size = kIa.nlevels ∧
    st.params.size = kIa.params.size ∧
    ∃ (hs : st.sort < kIa.indices.size) (hc : st.sort < kIa.ctors.size),
      (kIa.ctors[st.sort].size > 0 →
        kLevelLe kI.nlevels (.succ .zero) (kIa.level.inst st.levels) = true ∧
        kLevelLe kI.nlevels (kIa.level.inst st.levels) kI.level = true) ∧
      (∀ i (hi : i < kIa.indices[st.sort].size),
        let idxTy := (kIa.indices[st.sort][i]).instSubst st.levels
          (st.params.map (·.lift 0 i) ++ Array.ofFn (fun q : Fin i => KExpr.bvar (i - 1 - q.val))) 0
        ∃ idxTy', KExprWhnfRed kE kI ka kI.nlevels (kI.params.size + i) idxTy idxTy' ∧
          kExprNoOcc kE.size idxTy' = true) ∧
      (∀ c (hcLt : c < kIa.ctors[st.sort].size),
        let kcA := kIa.ctors[st.sort][c]
        ∃ childFields : List Nat,
          (∀ f (hf : f < kcA.ordinary.size),
            let ty := (kcA.ordinary[f].type).instSubst st.levels
              (st.params.map (·.lift 0 f) ++ Array.ofFn (fun q : Fin f => KExpr.bvar (f - 1 - q.val))) 0
            let prevChildren := childFields.filter (· < f)
            if f ∈ childFields then
              PosFieldType kE kI ka S f prevChildren 0 ty
            else
              ∃ ty', KExprWhnfRed kE kI ka kI.nlevels (kI.params.size + f) ty ty' ∧
                kExprNoOcc kE.size ty' = true ∧
                kExprAvoidsFields prevChildren f 0 ty' = true) ∧
          (∀ i (hi : i < kcA.targetIndices.size),
            let ti := (kcA.targetIndices[i]).instSubst st.levels
              (st.params.map (·.lift 0 kcA.ordinary.size) ++
                Array.ofFn (fun q : Fin kcA.ordinary.size => KExpr.bvar (kcA.ordinary.size - 1 - q.val))) 0
            kExprNoOcc kE.size ti = true ∧
            kExprAvoidsFields childFields kcA.ordinary.size 0 ti = true) ∧
          (∀ r (hr : r < kcA.recursive.size),
            let krf := kcA.recursive[r]
            (∀ j (hj : j < krf.tele.size),
              let shift := kcA.ordinary.size + j
              let bTy := (krf.tele[j]).instSubst st.levels
                (st.params.map (·.lift 0 shift) ++ Array.ofFn (fun q : Fin shift => KExpr.bvar (shift - 1 - q.val))) 0
              kExprNoOcc kE.size bTy = true ∧
              kExprAvoidsFields childFields kcA.ordinary.size j bTy = true) ∧
            (∀ i (hi : i < krf.indices.size),
              let shift := kcA.ordinary.size + krf.tele.size
              let rIdx := (krf.indices[i]).instSubst st.levels
                (st.params.map (·.lift 0 shift) ++ Array.ofFn (fun q : Fin shift => KExpr.bvar (shift - 1 - q.val))) 0
              kExprNoOcc kE.size rIdx = true ∧
              kExprAvoidsFields childFields kcA.ordinary.size krf.tele.size rIdx = true) ∧
            match krf.target with
            | .inl s₁ => ⟨st.cPos, s₁, st.levels, st.params⟩ ∈ S
            | .inr a₁ =>
              ∃ (ha₁ : a₁ < kIa.auxSorts.size),
                let kaux₁ := kIa.auxSorts[a₁]
                ⟨kaux₁.containerPos, kaux₁.sort,
                 kaux₁.levels.map (·.inst st.levels),
                 kaux₁.params.map (·.instSubst st.levels st.params 0)⟩ ∈ S))

/-- Fuel-free consistency admission predicate for a genuinely nested inductive block `kI` over `kE`,
matching `ideas/nested-inductive-consistency.md`:
1. Strictly positive primary level at every valuation (`1 ≤ kI.level`, rejecting level zero and `Sort u`).
2. Primary ordinary field `LevelOK` and `selfPos`-free recursive binder telescopes and child keys.
3. Auxiliary IH binder telescopes and child keys are `selfPos`-free.
4. A finite closed positive public presentation graph `S` containing every auxiliary view of `kI`
   where every state satisfies `PosStateValid` (stored-body level bounds, fixed index domains,
   strict positivity on all specialized ordinary fields without child-field dependency, fixed
   output keys, fixed recursive binders/keys, and closure under all earlier recursive targets). -/
def NestedAdmissible (kE : KEnv) (kI : KInductive) (ka : KAccel := {}) : Prop :=
  kLevelLe kI.nlevels (.succ .zero) kI.level = true ∧
  (∀ s (hs : s < kI.ctors.size) c (hc : c < kI.ctors[s].size),
    let kc := kI.ctors[s][c]
    (∀ f (hf : f < kc.ordinary.size),
      kLevelLe kI.nlevels (.imax kc.ordinary[f].level kI.level) kI.level = true) ∧
    (∀ r (hr : r < kc.recursive.size),
      kExprArrNoOcc kE.size kc.recursive[r].tele = true ∧
      kExprArrNoOcc kE.size kc.recursive[r].indices = true)) ∧
  (∀ a (ha : a < kI.auxSorts.size) c (hc : c < kI.auxSorts[a].ctors.size),
    let kac := kI.auxSorts[a].ctors[c]
    kac.ihTele.all (kExprArrNoOcc kE.size) = true ∧
    kac.ihIndices.all (kExprArrNoOcc kE.size) = true) ∧
  ∃ S : List PosState,
    (∀ a (ha : a < kI.auxSorts.size),
      let kaux := kI.auxSorts[a]
      ⟨kaux.containerPos, kaux.sort, kaux.levels, kaux.params⟩ ∈ S) ∧
    (∀ st ∈ S, PosStateValid kE kI ka S st)

/-- Executable check of `PosFieldType` against a closed state list `S`. -/
def checkPosFieldType (fuel : Nat) (kE : KEnv) (kI : KInductive) (ka : KAccel) (S : List PosState)
    (f : Nat) (childFields : List Nat) (dDepth : Nat) (ty : KExpr) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    let depth := kI.params.size + f + dDepth
    match kExprWhnf kE kI ka kI.nlevels depth fuel ty with
    | .forallE dom body =>
      let dom' := kExprWhnf kE kI ka kI.nlevels depth fuel dom
      kExprNoOcc kE.size dom' &&
      kExprAvoidsFields childFields f dDepth dom' &&
      checkPosFieldType fuel' kE kI ka S f childFields (dDepth + 1) body
    | .ind p s' ls' ps' is' =>
      if p == kE.size then
        s' < kI.indices.size &&
        ls' == FLevel.params kI.nlevels &&
        ps' == Array.ofFn (fun q : Fin kI.params.size => KExpr.bvar (depth - 1 - q.val)) &&
        kExprArrNoOcc kE.size is' &&
        is'.all (kExprAvoidsFields childFields f dDepth)
      else if p < kE.size then
        kExprArrNoOcc kE.size is' &&
        is'.all (kExprAvoidsFields childFields f dDepth) &&
        match kExprArrLower (f + dDepth) 0 ps' with
        | some psBase => S.contains ⟨p, s', ls', psBase⟩
        | none => false
      else false
    | _ => false

/-- Check ordinary fields of `kcA` against `S`, returning the list of positive child field positions. -/
def checkPosOrdFields (fuel : Nat) (kE : KEnv) (kI : KInductive) (ka : KAccel) (S : List PosState)
    (st : PosState) (ords : Array KField) : Option (List Nat) :=
  let rec go (f : Nat) (childFields : List Nat) : Option (List Nat) :=
    if h : f < ords.size then
      let args := st.params.map (·.lift 0 f) ++ Array.ofFn (fun q : Fin f => KExpr.bvar (f - 1 - q.val))
      let ty := ords[f].type.instSubst st.levels args 0
      let ty' := kExprWhnf kE kI ka kI.nlevels (kI.params.size + f) fuel ty
      if kExprNoOcc kE.size ty' then
        if kExprAvoidsFields childFields f 0 ty' then
          go (f + 1) childFields
        else none
      else
        if checkPosFieldType fuel kE kI ka S f childFields 0 ty then
          go (f + 1) (f :: childFields)
        else none
    else some childFields
  termination_by ords.size - f
  go 0 List.nil

/-- Executable 1-pass verification of `PosStateValid kE kI ka S st`. -/
def checkPosStateIn (fuel : Nat) (kE : KEnv) (kI : KInductive) (ka : KAccel) (S : List PosState) (st : PosState) : Bool :=
  if hlt : st.cPos < kE.size then
    match kE[st.cPos] with
    | .«inductive» kIa =>
      if st.levels.size == kIa.nlevels && st.params.size == kIa.params.size then
        if hs : st.sort < kIa.indices.size then
          if hc : st.sort < kIa.ctors.size then
            let idxTele := kIa.indices[st.sort]
            let csA := kIa.ctors[st.sort]
            let levelOk :=
              if csA.size > 0 then
                kLevelLe kI.nlevels (.succ .zero) (kIa.level.inst st.levels) &&
                kLevelLe kI.nlevels (kIa.level.inst st.levels) kI.level
              else true
            let idxOk := (List.range idxTele.size).all fun i =>
              if hi : i < idxTele.size then
                let args := st.params.map (·.lift 0 i) ++ Array.ofFn (fun q : Fin i => KExpr.bvar (i - 1 - q.val))
                let idxTy := idxTele[i].instSubst st.levels args 0
                kExprNoOcc kE.size (kExprWhnf kE kI ka kI.nlevels (kI.params.size + i) fuel idxTy)
              else false
            let ctorsOk := (List.range csA.size).all fun c =>
              if hcLt : c < csA.size then
                let kcA := csA[c]
                match checkPosOrdFields fuel kE kI ka S st kcA.ordinary with
                | none => false
                | some childFields =>
                  let nOrd := kcA.ordinary.size
                  let tgtOk := (List.range kcA.targetIndices.size).all fun i =>
                    if hi : i < kcA.targetIndices.size then
                      let args := st.params.map (·.lift 0 nOrd) ++
                        Array.ofFn (fun q : Fin nOrd => KExpr.bvar (nOrd - 1 - q.val))
                      let ti := kcA.targetIndices[i].instSubst st.levels args 0
                      kExprNoOcc kE.size ti && kExprAvoidsFields childFields nOrd 0 ti
                    else false
                  let recOk := (List.range kcA.recursive.size).all fun r =>
                    if hr : r < kcA.recursive.size then
                      let krf := kcA.recursive[r]
                      let teleOk := (List.range krf.tele.size).all fun j =>
                        if hj : j < krf.tele.size then
                          let shift := nOrd + j
                          let args := st.params.map (·.lift 0 shift) ++
                            Array.ofFn (fun q : Fin shift => KExpr.bvar (shift - 1 - q.val))
                          let bTy := krf.tele[j].instSubst st.levels args 0
                          kExprNoOcc kE.size bTy && kExprAvoidsFields childFields nOrd j bTy
                        else false
                      let idxROk := (List.range krf.indices.size).all fun i =>
                        if hi : i < krf.indices.size then
                          let shift := nOrd + krf.tele.size
                          let args := st.params.map (·.lift 0 shift) ++
                            Array.ofFn (fun q : Fin shift => KExpr.bvar (shift - 1 - q.val))
                          let rIdx := krf.indices[i].instSubst st.levels args 0
                          kExprNoOcc kE.size rIdx && kExprAvoidsFields childFields nOrd krf.tele.size rIdx
                        else false
                      let tgtStateOk :=
                        match krf.target with
                        | .inl s₁ => S.contains ⟨st.cPos, s₁, st.levels, st.params⟩
                        | .inr a₁ =>
                          if ha₁ : a₁ < kIa.auxSorts.size then
                            let kaux₁ := kIa.auxSorts[a₁]
                            S.contains ⟨kaux₁.containerPos, kaux₁.sort,
                              kaux₁.levels.map (·.inst st.levels),
                              kaux₁.params.map (·.instSubst st.levels st.params 0)⟩
                          else false
                      teleOk && idxROk && tgtStateOk
                    else false
                  tgtOk && recOk
              else false
            levelOk && idxOk && ctorsOk
          else false
        else false
      else false
    | _ => false
  else false

/-- Executable verifier for a closed positive presentation graph `S`. -/
def checkPosGraph (fuel : Nat) (kE : KEnv) (kI : KInductive) (ka : KAccel) (S : List PosState) : Bool :=
  (List.range kI.auxSorts.size).all (fun a =>
    if ha : a < kI.auxSorts.size then
      let kaux := kI.auxSorts[a]
      S.contains ⟨kaux.containerPos, kaux.sort, kaux.levels, kaux.params⟩
    else false) &&
  S.all (checkPosStateIn fuel kE kI ka S)

/-- Collect successor `PosState`s referenced by a positive ordinary field type `ty`. -/
def collectPosFieldStates (fuel : Nat) (kE : KEnv) (kI : KInductive) (ka : KAccel)
    (f : Nat) (dDepth : Nat) (ty : KExpr) : Option (List PosState) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let depth := kI.params.size + f + dDepth
    match kExprWhnf kE kI ka kI.nlevels depth fuel ty with
    | .forallE _ body => collectPosFieldStates fuel' kE kI ka f (dDepth + 1) body
    | .ind p s' ls' ps' _ =>
      if p == kE.size then some List.nil
      else if p < kE.size then
        match kExprArrLower (f + dDepth) 0 ps' with
        | some psBase => some [⟨p, s', ls', psBase⟩]
        | none => none
      else none
    | _ => none

/-- Collect all successor `PosState`s reachable in one step from `st` across all constructors of `st`. -/
def stepPosState (fuel : Nat) (kE : KEnv) (kI : KInductive) (ka : KAccel) (st : PosState) : Option (List PosState) :=
  if hlt : st.cPos < kE.size then
    match kE[st.cPos] with
    | .«inductive» kIa =>
      if hc : st.sort < kIa.ctors.size then
        let csA := kIa.ctors[st.sort]
        let rec goCtors (c : Nat) (acc : List PosState) : Option (List PosState) :=
          if hcl : c < csA.size then
            let kcA := csA[c]
            let rec goOrds (f : Nat) (accO : List PosState) : Option (List PosState) :=
              if hf : f < kcA.ordinary.size then
                let args := st.params.map (·.lift 0 f) ++ Array.ofFn (fun q : Fin f => KExpr.bvar (f - 1 - q.val))
                let ty := kcA.ordinary[f].type.instSubst st.levels args 0
                let ty' := kExprWhnf kE kI ka kI.nlevels (kI.params.size + f) fuel ty
                if kExprNoOcc kE.size ty' then
                  goOrds (f + 1) accO
                else
                  match collectPosFieldStates fuel kE kI ka f 0 ty with
                  | some nexts => goOrds (f + 1) (nexts ++ accO)
                  | none => none
              else some accO
            termination_by kcA.ordinary.size - f
            let rec goRecs (r : Nat) (accR : List PosState) : Option (List PosState) :=
              if hr : r < kcA.recursive.size then
                match kcA.recursive[r].target with
                | .inl s₁ =>
                  goRecs (r + 1) (⟨st.cPos, s₁, st.levels, st.params⟩ :: accR)
                | .inr a₁ =>
                  if ha₁ : a₁ < kIa.auxSorts.size then
                    let kaux₁ := kIa.auxSorts[a₁]
                    let st₁ : PosState := ⟨kaux₁.containerPos, kaux₁.sort,
                      kaux₁.levels.map (·.inst st.levels),
                      kaux₁.params.map (·.instSubst st.levels st.params 0)⟩
                    goRecs (r + 1) (st₁ :: accR)
                  else none
              else some accR
            termination_by kcA.recursive.size - r
            match goOrds 0 acc with
            | none => none
            | some acc1 =>
              match goRecs 0 acc1 with
              | none => none
              | some acc2 => goCtors (c + 1) acc2
          else some acc
        termination_by csA.size - c
        goCtors 0 List.nil
      else none
    | _ => none
  else none

/-- Discover the finite closed positive presentation graph reachable from `kI.auxSorts`. -/
def discoverPosStates (fuel : Nat) (kE : KEnv) (kI : KInductive) (ka : KAccel := {}) : Option (List PosState) :=
  let init : List PosState := kI.auxSorts.toList.map fun kaux =>
    ⟨kaux.containerPos, kaux.sort, kaux.levels, kaux.params⟩
  let rec loop : Nat → List PosState → List PosState → Option (List PosState)
    | _, List.nil, visited => some visited
    | 0, _ :: _, _ => none
    | budget + 1, st :: rest, visited =>
      if visited.contains st then
        loop budget rest visited
      else
        match stepPosState fuel kE kI ka st with
        | none => none
        | some nexts => loop budget (nexts ++ rest) (st :: visited)
  loop fuel init List.nil

/-- Executable consistency admission check for a genuinely nested inductive block `kI` over `kE`,
certified by `checkNestedConsistency_sound` to imply `NestedAdmissible kE kI ka`. -/
def checkNestedConsistency (fuel : Nat) (kE : KEnv) (kI : KInductive) (ka : KAccel := {}) : Bool :=
  let selfPos := kE.size
  kLevelLe kI.nlevels (.succ .zero) kI.level &&
  (List.range kI.ctors.size).all (fun s =>
    if hs : s < kI.ctors.size then
      (List.range kI.ctors[s].size).all fun c =>
        if hc : c < kI.ctors[s].size then
          let kc := kI.ctors[s][c]
          (List.range kc.ordinary.size).all (fun f =>
            if hf : f < kc.ordinary.size then
              kLevelLe kI.nlevels (.imax kc.ordinary[f].level kI.level) kI.level
            else false) &&
          (List.range kc.recursive.size).all (fun r =>
            if hr : r < kc.recursive.size then
              kExprArrNoOcc selfPos kc.recursive[r].tele &&
              kExprArrNoOcc selfPos kc.recursive[r].indices
            else false)
        else false
    else false) &&
  (List.range kI.auxSorts.size).all (fun a =>
    if ha : a < kI.auxSorts.size then
      (List.range kI.auxSorts[a].ctors.size).all fun c =>
        if hc : c < kI.auxSorts[a].ctors.size then
          let kac := kI.auxSorts[a].ctors[c]
          kac.ihTele.all (kExprArrNoOcc selfPos) &&
          kac.ihIndices.all (kExprArrNoOcc selfPos)
        else false
    else false) &&
  match discoverPosStates fuel kE kI ka with
  | some S => checkPosGraph fuel kE kI ka S
  | none => false

/-- Exhaustion-aware shared checker for `def`, `theorem` (`requireProp = true`), and `opaque`.
Returns `.error true` on fuel exhaustion and `.error false` on definite rejection. -/
def checkConstDeclRes (fuel : Nat) (kE : KEnv) (nlevels : Nat) (ty val : KExpr)
    (requireProp : Bool) (ka : KAccel := {}) : Except Bool Unit :=
  let ρ := VEnv.mk (FLevel.params nlevels) List.nil
  match inferM kE ka nlevels fuel VCtx.empty ty ρ Store.empty with
  | .error hf => .error hf
  | .ok (tTy, st1) =>
    match whnfM kE ka nlevels fuel true VCtx.empty tTy st1 with
    | .error hf => .error hf
    | .ok (.sort u, st2) =>
      if !requireProp || kLevelEq nlevels u .zero then
        match evalM kE ka nlevels fuel ty ρ st2 with
        | .error hf => .error hf
        | .ok (vTy, st3) =>
          match inferM kE ka nlevels fuel VCtx.empty val ρ st3 with
          | .error hf => .error hf
          | .ok (tVal, st4) =>
            let (eqOk, st5) := convM kE ka nlevels fuel VCtx.empty tVal vTy st4
            if eqOk then .ok () else .error st5.hitFuel
      else .error false
    | .ok (_, _) => .error false

/-- Shared checker for `def`, `theorem` (`requireProp = true`), and `opaque` declarations. -/
def checkConstDecl (fuel : Nat) (kE : KEnv) (nlevels : Nat) (ty val : KExpr)
    (requireProp : Bool) (ka : KAccel := {}) : Bool :=
  (checkConstDeclRes fuel kE nlevels ty val requireProp ka).isOk

/-- Exhaustion-aware declaration checker returning `.error true` on fuel exhaustion
and `.error false` on definite rejection. -/
def checkDeclRes (fuel : Nat) (kE : KEnv) (d : KDecl) (ka : KAccel := {}) : Except Bool KEnv :=
  match d with
  | .«axiom» nlevels ty =>
    let ρ := VEnv.mk (FLevel.params nlevels) List.nil
    match inferM kE ka nlevels fuel VCtx.empty ty ρ Store.empty with
    | .error hf => .error hf
    | .ok (tTy, st1) =>
      match whnfM kE ka nlevels fuel true VCtx.empty tTy st1 with
      | .ok (.sort _, _) => .ok (kE.push (.«axiom» nlevels ty))
      | .ok (_, _) => .error false
      | .error hf => .error hf
  | .«def» nlevels ty val hintHeight? =>
    match checkConstDeclRes fuel kE nlevels ty val false ka with
    | .ok () => .ok (kE.push (.«def» nlevels ty val (hintHeight?.getD (kExprMaxHeight kE val + 1))))
    | .error hf => .error hf
  | .«theorem» nlevels ty val =>
    match checkConstDeclRes fuel kE nlevels ty val true ka with
    | .ok () => .ok (kE.push (.«theorem» nlevels ty))
    | .error hf => .error hf
  | .«opaque» nlevels ty val =>
    match checkConstDeclRes fuel kE nlevels ty val false ka with
    | .ok () => .ok (kE.push (.«opaque» nlevels ty))
    | .error hf => .error hf
  | .quot eqPos =>
    match kE[eqPos]? with
    | some (.«inductive» kEq) =>
      if KEq.isEq kEq then .ok (kE.push (.quot eqPos)) else .error false
    | _ => .error false
  | .«inductive» kI =>
    if kI.auxSorts.isEmpty then
      match checkOrdinaryInductiveRes fuel kE kI ka with
      | .ok () => .ok (kE.push (.«inductive» kI))
      | .error hf => .error hf
    else
      match checkGeneralInductiveRes fuel kE kI ka with
      | .error hf => .error hf
      | .ok () =>
        if checkNestedConsistency fuel kE kI ka then .ok (kE.push (.«inductive» kI))
        else .error false

/-- Check and admit a single declaration `d : KDecl` into `kE : KEnv`, threading one
memoisation `Store` across all checks of that declaration. -/
def checkDecl (fuel : Nat) (kE : KEnv) (d : KDecl) (ka : KAccel := {}) : Option KEnv :=
  (checkDeclRes fuel kE d ka).toOption

theorem checkDeclRes_ok_iff {fuel : Nat} {kE kE' : KEnv} {d : KDecl} {ka : KAccel} :
    checkDeclRes fuel kE d ka = .ok kE' ↔ checkDecl fuel kE d ka = some kE' := by
  unfold checkDecl
  cases checkDeclRes fuel kE d ka <;> simp [Except.toOption]

/-- Check a stream of declarations `ds : List KDecl` starting from `kE`. -/
def checkDecls (fuel : Nat) (kE : KEnv) (ds : List KDecl) (ka : KAccel := {}) : Option KEnv :=
  match ds with
  | List.nil => some kE
  | d :: ds => do
    let kE' ← checkDecl fuel kE d ka
    checkDecls fuel kE' ds ka

/-- Check a stream of axiom-free ordinary (`SetSmall`) declarations, guaranteeing `Metalean.consistency`. -/
def checkDeclSmall (fuel : Nat) (kE : KEnv) (d : KDecl) (ka : KAccel := {}) : Option KEnv :=
  match d with
  | .«axiom» _ _ => none
  | .«inductive» kI =>
    if checkOrdinaryInductive fuel kE kI ka then some (kE.push (.«inductive» kI)) else none
  | d => checkDecl fuel kE d ka

def checkDeclsSmall (fuel : Nat) (kE : KEnv) (ds : List KDecl) (ka : KAccel := {}) : Option KEnv :=
  match ds with
  | List.nil => some kE
  | d :: ds => do
    let kE' ← checkDeclSmall fuel kE d ka
    checkDeclsSmall fuel kE' ds ka

end Metalean.Checker.Value
