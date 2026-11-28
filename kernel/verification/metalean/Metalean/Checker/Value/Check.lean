/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Soundness
public import Metalean.Checker.Value.NoRecSound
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
  | def (nlevels : Nat) (ty val : KExpr)
  | theorem (nlevels : Nat) (ty val : KExpr)
  | opaque (nlevels : Nat) (ty val : KExpr)
  | quot (eqPos : Nat)
  | inductive (I : KInductive)
  deriving Inhabited

mutual
/-- Compute maximum height of definitions referenced by `e`, used for δ-unfolding priority. -/
def kExprMaxHeight (kE : KEnv) : KExpr → Nat
  | .bvar _ | .sort _ => 0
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

/-- Check a telescope `tele` of types in `kE` over an already-checked context of length `baseLen`
with fresh variable values `vs` (snoc-list, newest first), threading a memoisation `Store`.
If `levelBound? = some lv`, also enforces `imax u lv ≤ lv` (`Inductive.LevelOK`).
Returns the extended snoc-list of fresh variable values. -/
def checkKTeleTypesM (kE : KEnv) (ℓ fuel baseLen : Nat) (levelBound? : Option FLevel)
    (vs : List Val) (tele : Array KExpr) : StoreM (List Val) :=
  let rec go (i : Nat) (curVs : List Val) (st : Store) : Option (List Val × Store) :=
    if h : i < tele.size then
      let depth := baseLen + i
      let ρ := VEnv.mk (FLevel.params ℓ) curVs
      match inferM kE ℓ fuel depth tele[i] ρ st with
      | none => none
      | some (ty, st1) =>
        match whnfM kE ℓ fuel true depth ty st1 with
        | none => none
        | some (wty, st2) =>
          match wty with
          | .sort u =>
            let lvOk := match levelBound? with
              | some lv => kLevelLe ℓ (.imax u lv) lv
              | none => true
            if lvOk then
              match evalM kE ℓ fuel tele[i] ρ st2 with
              | none => none
              | some (vty, st3) =>
                go (i + 1) (Val.neutral (.var depth vty) List.nil :: curVs) st3
            else none
          | _ => none
    else some (curVs, st)
  termination_by tele.size - i
  go 0 vs

/-- Pure entry point for `checkKTeleTypesM` starting from `Store.empty`. -/
def checkKTeleTypes (kE : KEnv) (ℓ fuel baseLen : Nat) (levelBound? : Option FLevel)
    (vs : List Val) (tele : Array KExpr) : Option (List Val) :=
  (checkKTeleTypesM kE ℓ fuel baseLen levelBound? vs tele Store.empty).map Prod.fst

/-- Check ordinary fields `ords` of a primary constructor, threading a memoisation `Store`
and returning the extended snoc-list of fresh variable values (`ps ++ ords`). -/
def checkKOrdFieldsM (kE : KEnv) (kI : KInductive) (fuel : Nat) (requireSmall : Bool)
    (psVs : List Val) (ords : Array KField) : StoreM (List Val) :=
  let nparams := kI.params.size
  let rec go (f : Nat) (curVs : List Val) (st : Store) : Option (List Val × Store) :=
    if h : f < ords.size then
      let kf := ords[f]
      let depth := nparams + f
      let ρ := VEnv.mk (FLevel.params kI.nlevels) curVs
      if checkLevelValid kI.nlevels kf.level then
        match inferM kE kI.nlevels fuel depth kf.type ρ st with
        | none => none
        | some (t, st1) =>
          let (eqOk, st2) := convM kE kI.nlevels fuel depth t (.sort kf.level) st1
          if eqOk then
            if !requireSmall || kLevelLe kI.nlevels (.imax kf.level kI.level) kI.level then
              match evalM kE kI.nlevels fuel kf.type ρ st2 with
              | none => none
              | some (vty, st3) =>
                go (f + 1) (Val.neutral (.var depth vty) List.nil :: curVs) st3
            else none
          else none
      else none
    else some (curVs, st)
  termination_by ords.size - f
  go 0 psVs

/-- Pure entry point for `checkKOrdFieldsM` starting from `Store.empty`. -/
def checkKOrdFields (kE : KEnv) (kI : KInductive) (fuel : Nat) (requireSmall : Bool)
    (psVs : List Val) (ords : Array KField) : Option (List Val) :=
  (checkKOrdFieldsM kE kI fuel requireSmall psVs ords Store.empty).map Prod.fst

/-- Simple `StoreM` loop over `0 .. n-1`, threading the memoisation `Store`. -/
def allMStore (n : Nat) (f : Nat → StoreM Unit) : StoreM Unit :=
  let rec go (i : Nat) (st : Store) : Option (Unit × Store) :=
    if i < n then
      match f i st with
      | some ((), st') => go (i + 1) st'
      | none => none
    else some ((), st)
  termination_by n - i
  go 0

theorem allMStore_inv {Inv : Store → Prop} {n : Nat} {f : Nat → StoreM Unit} {st st' : Store}
    (hInv : Inv st)
    (hf : ∀ i s₁ s₂, i < n → Inv s₁ → f i s₁ = some ((), s₂) → Inv s₂)
    (h : allMStore n f st = some ((), st')) :
    Inv st' := by
  have hgo : ∀ i st₁, Inv st₁ → allMStore.go n f i st₁ = some ((), st') → Inv st' := by
    intro i
    induction hrem : n - i generalizing i with
    | zero =>
      intro st₁ hi hcall
      unfold allMStore.go at hcall
      have hge : ¬(i < n) := by omega
      simp only [hge, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcall
      exact hcall.2 ▸ hi
    | succ d ih =>
      intro st₁ hi hcall
      unfold allMStore.go at hcall
      have hilt : i < n := by omega
      simp only [hilt, ↓reduceIte] at hcall
      cases hfi : f i st₁ with
      | none => rw [hfi] at hcall; cases hcall
      | some p =>
        obtain ⟨⟨⟩, st₂⟩ := p
        rw [hfi] at hcall
        exact ih (i + 1) (by omega) st₂ (hf i st₁ st₂ hilt hi hfi) hcall
  exact hgo 0 st hInv h

theorem allMStore_eq_some {Inv : Store → Prop} {n : Nat} {f : Nat → StoreM Unit} {st st' : Store}
    (hInv : Inv st)
    (hf : ∀ i s₁ s₂, i < n → Inv s₁ → f i s₁ = some ((), s₂) → Inv s₂)
    (h : allMStore n f st = some ((), st')) :
    Inv st' ∧ ∀ i < n, ∃ s₁ s₂, Inv s₁ ∧ Inv s₂ ∧ f i s₁ = some ((), s₂) := by
  have hgo : ∀ i st₁, Inv st₁ → allMStore.go n f i st₁ = some ((), st') →
      Inv st' ∧ ∀ j, i ≤ j → j < n → ∃ s₁ s₂, Inv s₁ ∧ Inv s₂ ∧ f j s₁ = some ((), s₂) := by
    intro i
    induction hrem : n - i generalizing i with
    | zero =>
      intro st₁ hi hcall
      unfold allMStore.go at hcall
      have hge : ¬(i < n) := by omega
      simp only [hge, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcall
      exact ⟨hcall.2 ▸ hi, fun j hij hj => by omega⟩
    | succ d ih =>
      intro st₁ hi hcall
      unfold allMStore.go at hcall
      have hilt : i < n := by omega
      simp only [hilt, ↓reduceIte] at hcall
      cases hfi : f i st₁ with
      | none => rw [hfi] at hcall; cases hcall
      | some p =>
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

/-- Check an ordinary (non-nested, small, predecessor-scoped) inductive block in `kE`,
threading a single memoisation `Store` across the entire block.
Guarantees BOTH `InductiveBlockWF E I` AND `I.SetSmall E` (`Entry.SetSupported`). -/
def checkOrdinaryInductive (fuel : Nat) (kE : KEnv) (kI : KInductive) : Bool :=
  ((do
    StoreM.guard (kI.auxSorts.isEmpty)
    StoreM.guard (checkLevelValid kI.nlevels kI.level)
    StoreM.guard (kI.indices.size == kI.ctors.size)
    let fls := FLevel.params kI.nlevels
    -- (M1) params
    let psVs ← checkKTeleTypesM kE kI.nlevels fuel 0 none List.nil kI.params
    let nparams := kI.params.size
    -- (M2) indices
    allMStore kI.indices.size fun s => do
      let idxTele ← StoreM.ofOption kI.indices[s]?
      let _ ← checkKTeleTypesM kE kI.nlevels fuel nparams none psVs idxTele
      pure ()
    -- (M3), (M4a), (M4b), (M5) ctors
    allMStore kI.ctors.size fun s => do
      let cs ← StoreM.ofOption kI.ctors[s]?
      let idxTeleS ← StoreM.ofOption kI.indices[s]?
      allMStore cs.size fun c => do
        let kc ← StoreM.ofOption cs[c]?
        -- (M3) ordinary fields with `LevelOK`
        let ordVs ← checkKOrdFieldsM kE kI fuel true psVs kc.ordinary
        let nfields := kc.ordinary.size
        let ordDepth := nparams + nfields
        -- (M5) target indices in `kE`
        let _ ← checkTeleStore
          (inferM kE kI.nlevels fuel ordDepth · (VEnv.mk fls ordVs))
          (evalM kE kI.nlevels fuel · (VEnv.mk fls ordVs))
          (evalM kE kI.nlevels fuel)
          (convM kE kI.nlevels fuel ordDepth)
          fls psVs idxTeleS kc.targetIndices
        -- (M4) recursive fields (ordinary: target = .inl s₁, tele with `LevelOK`, indices in `kE`)
        allMStore kc.recursive.size fun r => do
          let krf ← StoreM.ofOption kc.recursive[r]?
          match krf.target with
          | Sum.inl s₁ => do
            let idxTele1 ← StoreM.ofOption kI.indices[s₁]?
            let rfVs ← checkKTeleTypesM kE kI.nlevels fuel ordDepth (some kI.level) ordVs krf.tele
            let rfDepth := ordDepth + krf.tele.size
            let _ ← checkTeleStore
              (inferM kE kI.nlevels fuel rfDepth · (VEnv.mk fls rfVs))
              (evalM kE kI.nlevels fuel · (VEnv.mk fls rfVs))
              (evalM kE kI.nlevels fuel)
              (convM kE kI.nlevels fuel rfDepth)
              fls psVs idxTele1 krf.indices
            pure ()
          | Sum.inr _ => StoreM.fail) Store.empty).isSome

/-- Check a general (possibly nested or self-indexed) inductive block in `kE` against `(M1)`–`(M8)`.
Uses the memoised value checker (sharing one `Store` across the block) for predecessor-scoped parts
`(M1)`–`(M3)`, `(M4a)`, `(M5)` and the `NoRec` family-only checker for `(M4b)`, `(M7)`, `(M8)`. -/
def checkGeneralInductive (fuel : Nat) (kE : KEnv) (kI : KInductive) : Bool :=
  ((do
    StoreM.guard (checkLevelValid kI.nlevels kI.level)
    StoreM.guard (kI.indices.size == kI.ctors.size)
    let fls := FLevel.params kI.nlevels
    let selfPos := kE.size
    let nparams := kI.params.size
    -- (M1) params
    let psVs ← checkKTeleTypesM kE kI.nlevels fuel 0 none List.nil kI.params
    -- (M2) indices
    allMStore kI.indices.size fun s => do
      let idxTele ← StoreM.ofOption kI.indices[s]?
      let _ ← checkKTeleTypesM kE kI.nlevels fuel nparams none psVs idxTele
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
        -- (M3) ordinary fields
        let ordVs ← checkKOrdFieldsM kE kI fuel false psVs kc.ordinary
        let nfields := kc.ordinary.size
        let ordDepth := nparams + nfields
        let ordTele := kc.ordinary.map KField.type
        -- (M5) target indices in `kE`
        let _ ← checkTeleStore
          (inferM kE kI.nlevels fuel ordDepth · (VEnv.mk fls ordVs))
          (evalM kE kI.nlevels fuel · (VEnv.mk fls ordVs))
          (evalM kE kI.nlevels fuel)
          (convM kE kI.nlevels fuel ordDepth)
          fls psVs idxTeleS kc.targetIndices
        -- (M4a) rf.tele in `kE` + (M4b) rf.indices in `DefeqNoRec`
        allMStore kc.recursive.size fun r => do
          let krf ← StoreM.ofOption kc.recursive[r]?
          let _ ← checkKTeleTypesM kE kI.nlevels fuel ordDepth none ordVs krf.tele
          StoreM.guard (krf.indices.all (·.noSelfCtorRecr selfPos))
          let (tLs, tPs, tIdxTele) ← StoreM.ofOption (getTargetIndexSpec kE kI krf.target (nfields + krf.tele.size))
          StoreM.guard (noRecCheckTeleArgs kE kI kI.nlevels fuel (kI.params ++ ordTele ++ krf.tele) tLs tPs tIdxTele krf.indices)
          pure ()) Store.empty).isSome

mutual
/-- Check that `pos` does not occur negatively (only strictly positively in container params). -/
def kExprNoNegOcc (pos : Nat) : KExpr → Bool
  | .bvar _ | .sort _ | .const _ _ => true
  | .ind p _ _ ps is =>
    if p == pos then
      kExprArrNoOcc pos ps && kExprArrNoOcc pos is
    else
      kExprArrNoNegOcc pos ps && kExprArrNoOcc pos is
  | .ctor p _ _ _ ps fds recFds =>
    p != pos && kExprArrNoOcc pos ps && kExprArrNoOcc pos fds && kExprArrNoOcc pos recFds
  | .recr p _ _ _ ps ms mins is maj =>
    p != pos && kExprArrNoOcc pos ps && kExprArrNoOcc pos ms &&
      kExprArrNoOcc pos mins && kExprArrNoOcc pos is && kExprNoOcc pos maj
  | .quot _ _ α r => kExprNoOcc pos α && kExprNoOcc pos r
  | .quotMk _ _ α r a => kExprNoOcc pos α && kExprNoOcc pos r && kExprNoOcc pos a
  | .quotLift _ _ _ α r β f h a =>
    kExprNoOcc pos α && kExprNoOcc pos r && kExprNoOcc pos β &&
      kExprNoOcc pos f && kExprNoOcc pos h && kExprNoOcc pos a
  | .quotInd _ _ α r β f a =>
    kExprNoOcc pos α && kExprNoOcc pos r && kExprNoOcc pos β &&
      kExprNoOcc pos f && kExprNoOcc pos a
  | .app f a => kExprNoOcc pos f && kExprNoOcc pos a
  | .lam t b => kExprNoOcc pos t && kExprNoNegOcc pos b
  | .forallE t b => kExprNoOcc pos t && kExprNoNegOcc pos b
  | .letE t v b => kExprNoOcc pos t && kExprNoOcc pos v && kExprNoNegOcc pos b

def kExprNoOcc (pos : Nat) : KExpr → Bool
  | .bvar _ | .sort _ | .const _ _ => true
  | .ind p _ _ ps is => p != pos && kExprArrNoOcc pos ps && kExprArrNoOcc pos is
  | .ctor p _ _ _ ps fds recFds =>
    p != pos && kExprArrNoOcc pos ps && kExprArrNoOcc pos fds && kExprArrNoOcc pos recFds
  | .recr p _ _ _ ps ms mins is maj =>
    p != pos && kExprArrNoOcc pos ps && kExprArrNoOcc pos ms &&
      kExprArrNoOcc pos mins && kExprArrNoOcc pos is && kExprNoOcc pos maj
  | .quot _ _ α r => kExprNoOcc pos α && kExprNoOcc pos r
  | .quotMk _ _ α r a => kExprNoOcc pos α && kExprNoOcc pos r && kExprNoOcc pos a
  | .quotLift _ _ _ α r β f h a =>
    kExprNoOcc pos α && kExprNoOcc pos r && kExprNoOcc pos β &&
      kExprNoOcc pos f && kExprNoOcc pos h && kExprNoOcc pos a
  | .quotInd _ _ α r β f a =>
    kExprNoOcc pos α && kExprNoOcc pos r && kExprNoOcc pos β &&
      kExprNoOcc pos f && kExprNoOcc pos a
  | .app f a => kExprNoOcc pos f && kExprNoOcc pos a
  | .lam t b | .forallE t b => kExprNoOcc pos t && kExprNoOcc pos b
  | .letE t v b => kExprNoOcc pos t && kExprNoOcc pos v && kExprNoOcc pos b

def kExprListNoNegOcc (pos : Nat) : List KExpr → Bool
  | List.nil => true
  | x :: xs => kExprNoNegOcc pos x && kExprListNoNegOcc pos xs

def kExprArrNoNegOcc (pos : Nat) (xs : Array KExpr) : Bool :=
  kExprListNoNegOcc pos xs.toList

def kExprListNoOcc (pos : Nat) : List KExpr → Bool
  | List.nil => true
  | x :: xs => kExprNoOcc pos x && kExprListNoOcc pos xs

def kExprArrNoOcc (pos : Nat) (xs : Array KExpr) : Bool :=
  kExprListNoOcc pos xs.toList
end

/-- Check the decidable consistency admission conditions of `ideas/nested-inductive-consistency.md`
on a nested inductive block `kI` over `kE`:
- Ordinary fields satisfy `LevelOK`; recursive binder telescopes and child keys do not mention `selfPos`.
- Every auxiliary view satisfies relevance `(M6)` and stored-body universe bounds.
- Every specialized container index telescope, non-IH ordinary field, container recursive binder
  telescope, container output key (`targetIndices`), and IH binder/index telescope is `selfPos`-free
  (ruling out `Neg`, `Cont`, `D`, `Stamp`, `Bad`, `Small/Big`, `PBox`, `Evil` while admitting
  `Tree`/`List`, `VT`/`Vec`, `Rose`, `Phantom (T → Bool)`, and `AppBox (fun Y => Y) T`). -/
def checkNestedConsistency (kE : KEnv) (kI : KInductive) : Bool :=
  let selfPos := kE.size
  kI.ctors.all (fun cs =>
    cs.all fun kc =>
      kc.ordinary.all (fun kf => kLevelLe kI.nlevels (.imax kf.level kI.level) kI.level) &&
      kc.recursive.all (fun krf =>
        kExprArrNoOcc selfPos krf.tele && kExprArrNoOcc selfPos krf.indices)) &&
  kI.auxSorts.all fun kaux =>
    match kE[kaux.containerPos]? with
    | some (.«inductive» kIa) =>
      let idxTeleOK :=
        match kIa.indices[kaux.sort]? with
        | some idxTele =>
          (List.range idxTele.size).all fun i =>
            let ty := (idxTele[i]?.getD default).instSubst kaux.levels
              (kaux.params.map (·.lift 0 i) ++ Array.ofFn (fun q : Fin i => KExpr.bvar (i - 1 - q.val))) 0
            kExprNoOcc selfPos ty
        | none => false
      let ctorsOK :=
        match kIa.ctors[kaux.sort]? with
        | some csA =>
          kaux.ctors.size == csA.size &&
          (List.range csA.size).all fun c =>
            let kcA := csA[c]?.getD default
            let kac := kaux.ctors[c]?.getD default
            let ihSet := kac.ihFieldPos
            -- Non-IH ordinary fields of container must not mention `selfPos`
            let ordOK := (List.range kcA.ordinary.size).all fun f =>
              if ihSet.contains f then true
              else
                let kf := kcA.ordinary[f]?.getD default
                let args := kaux.params.map (·.lift 0 f) ++
                  Array.ofFn (fun q : Fin f => KExpr.bvar (f - 1 - q.val))
                kExprNoOcc selfPos (kf.type.instSubst kaux.levels args 0)
            -- Container recursive binder telescopes must not mention `selfPos`
            let recTeleOK := kcA.recursive.all fun krf =>
              (List.range krf.tele.size).all fun j =>
                let shift := kcA.ordinary.size + j
                let args := kaux.params.map (·.lift 0 shift) ++
                  Array.ofFn (fun q : Fin shift => KExpr.bvar (shift - 1 - q.val))
                kExprNoOcc selfPos ((krf.tele[j]?.getD default).instSubst kaux.levels args 0)
            -- Container target output keys must not mention `selfPos`
            let tgtOK := kcA.targetIndices.all fun ti =>
              let args := kaux.params.map (·.lift 0 kcA.ordinary.size) ++
                Array.ofFn (fun q : Fin kcA.ordinary.size => KExpr.bvar (kcA.ordinary.size - 1 - q.val))
              kExprNoOcc selfPos (ti.instSubst kaux.levels args 0)
            ordOK && recTeleOK && tgtOK &&
            kac.ihTele.all (kExprArrNoOcc selfPos) &&
            kac.ihIndices.all (kExprArrNoOcc selfPos)
        | none => false
      idxTeleOK &&
      (kaux.ctors.isEmpty || kLevelLe kI.nlevels kI.level (.imax kI.level (kIa.level.inst kaux.levels))) &&
      (kLevelEq kI.nlevels kI.level .zero ||
        kLevelLe kI.nlevels (kIa.level.inst kaux.levels) kI.level) &&
      ctorsOK
    | _ => false

/-- Check and admit a single declaration `d : KDecl` into `kE : KEnv`, threading one
memoisation `Store` across all checks of that declaration. -/
def checkDecl (fuel : Nat) (kE : KEnv) : KDecl → Option KEnv
  | .«axiom» nlevels ty =>
    let ρ := VEnv.mk (FLevel.params nlevels) List.nil
    match inferM kE nlevels fuel 0 ty ρ Store.empty with
    | none => none
    | some (tTy, st1) =>
      match whnfM kE nlevels fuel true 0 tTy st1 with
      | some (.sort _, _) => some (kE.push (.«axiom» nlevels ty))
      | _ => none
  | .«def» nlevels ty val =>
    let ρ := VEnv.mk (FLevel.params nlevels) List.nil
    match inferM kE nlevels fuel 0 ty ρ Store.empty with
    | none => none
    | some (tTy, st1) =>
      match whnfM kE nlevels fuel true 0 tTy st1 with
      | some (.sort _, st2) =>
        match evalM kE nlevels fuel ty ρ st2 with
        | none => none
        | some (vTy, st3) =>
          match inferM kE nlevels fuel 0 val ρ st3 with
          | none => none
          | some (tVal, st4) =>
            if (convM kE nlevels fuel 0 tVal vTy st4).1 then
              let height := kExprMaxHeight kE val + 1
              some (kE.push (.«def» nlevels ty val height))
            else none
      | _ => none
  | .«theorem» nlevels ty val =>
    let ρ := VEnv.mk (FLevel.params nlevels) List.nil
    match inferM kE nlevels fuel 0 ty ρ Store.empty with
    | none => none
    | some (tTy, st1) =>
      match whnfM kE nlevels fuel true 0 tTy st1 with
      | some (.sort u, st2) =>
        if kLevelEq nlevels u .zero then
          match evalM kE nlevels fuel ty ρ st2 with
          | none => none
          | some (vTy, st3) =>
            match inferM kE nlevels fuel 0 val ρ st3 with
            | none => none
            | some (tVal, st4) =>
              if (convM kE nlevels fuel 0 tVal vTy st4).1 then
                some (kE.push (.«opaque» nlevels ty))
              else none
        else none
      | _ => none
  | .«opaque» nlevels ty val =>
    let ρ := VEnv.mk (FLevel.params nlevels) List.nil
    match inferM kE nlevels fuel 0 ty ρ Store.empty with
    | none => none
    | some (tTy, st1) =>
      match whnfM kE nlevels fuel true 0 tTy st1 with
      | some (.sort _, st2) =>
        match evalM kE nlevels fuel ty ρ st2 with
        | none => none
        | some (vTy, st3) =>
          match inferM kE nlevels fuel 0 val ρ st3 with
          | none => none
          | some (tVal, st4) =>
            if (convM kE nlevels fuel 0 tVal vTy st4).1 then
              some (kE.push (.«opaque» nlevels ty))
            else none
      | _ => none
  | .quot eqPos => do
    let some (.«inductive» kEq) := kE[eqPos]? | none
    guard (KEq.isEq kEq)
    some (kE.push (.quot eqPos))
  | .«inductive» kI =>
    if kI.auxSorts.isEmpty && checkOrdinaryInductive fuel kE kI then
      some (kE.push (.«inductive» kI))
    else if checkGeneralInductive fuel kE kI && checkNestedConsistency kE kI then
      some (kE.push (.«inductive» kI))
    else
      none

/-- Check a stream of declarations `ds : List KDecl` starting from `kE`. -/
def checkDecls (fuel : Nat) (kE : KEnv) : List KDecl → Option KEnv
  | List.nil => some kE
  | d :: ds => do
    let kE' ← checkDecl fuel kE d
    checkDecls fuel kE' ds

/-- Check a stream of axiom-free ordinary (`SetSmall`) declarations, guaranteeing `Metalean.consistency`. -/
def checkDeclSmall (fuel : Nat) (kE : KEnv) : KDecl → Option KEnv
  | .«axiom» _ _ => none
  | .«inductive» kI =>
    if checkOrdinaryInductive fuel kE kI then some (kE.push (.«inductive» kI)) else none
  | d => checkDecl fuel kE d

def checkDeclsSmall (fuel : Nat) (kE : KEnv) : List KDecl → Option KEnv
  | List.nil => some kE
  | d :: ds => do
    let kE' ← checkDeclSmall fuel kE d
    checkDeclsSmall fuel kE' ds

end Metalean.Checker.Value
