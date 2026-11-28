/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Level
public import Metalean.Checker.Acceleration.Literal
public import Metalean.Checker.Value.Projection
public import Metalean.Checker.Value.PartialHead
public import Metalean.Syntax.Env
public import Metalean.Syntax.Structure
public import Metalean.Level.Raw.Normalize
public import Metalean.Typing.Env.Defs
import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean.Checker.Value

open Metalean.Checker.Fast (FLevel)

/-! ### Pure level checks and their soundness -/

/-- Pure decidable equality check on universe levels at scope `ℓ`. -/
def kLevelEq (ℓ : Nat) (l₁ l₂ : FLevel) : Bool :=
  if l₁ == l₂ then true
  else
    match l₁.toRaw ℓ, l₂.toRaw ℓ with
    | some r₁, some r₂ =>
      r₁.normalize == r₂.normalize || decide ((⟦r₁⟧ : Level ℓ) = ⟦r₂⟧)
    | _, _ => false

/-- Pure decidable `≤` check on universe levels at scope `ℓ`. -/
def kLevelLe (ℓ : Nat) (l₁ l₂ : FLevel) : Bool :=
  match l₁.toRaw ℓ, l₂.toRaw ℓ with
  | some r₁, some r₂ => decide ((⟦r₁⟧ : Level ℓ) ≤ ⟦r₂⟧)
  | _, _ => false

/-- Pure check that an array of universe levels matches pairwise at scope `ℓ`. -/
def kLevelsEq (ℓ : Nat) (ls₁ ls₂ : Array FLevel) : Bool :=
  ls₁.size == ls₂.size &&
    (List.range ls₁.size).all fun i =>
      kLevelEq ℓ (ls₁[i]?.getD .zero) (ls₂[i]?.getD .zero)

theorem kLevelEq_sound {ℓ : Nat} {l₁ l₂ : FLevel} {r₁ r₂ : RawLevel ℓ}
    (h : kLevelEq ℓ l₁ l₂ = true)
    (h₁ : FLevel.Denotes l₁ r₁) (h₂ : FLevel.Denotes l₂ r₂) :
    (⟦r₁⟧ : Level ℓ) = ⟦r₂⟧ := by
  unfold kLevelEq at h
  split at h
  · rename_i heq
    have heq' : l₁ = l₂ := beq_iff_eq.mp heq
    subst heq'
    rw [h₁.unique h₂]
  · rw [FLevel.toRaw_eq_some_iff.mpr h₁, FLevel.toRaw_eq_some_iff.mpr h₂] at h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with hn | hd
    · exact Quotient.sound
        ((RawLevel.normalize_equiv r₁).symm.trans (hn ▸ RawLevel.normalize_equiv r₂))
    · exact hd

theorem kLevelLe_sound {ℓ : Nat} {l₁ l₂ : FLevel} {r₁ r₂ : RawLevel ℓ}
    (h : kLevelLe ℓ l₁ l₂ = true)
    (h₁ : FLevel.Denotes l₁ r₁) (h₂ : FLevel.Denotes l₂ r₂) :
    (⟦r₁⟧ : Level ℓ) ≤ ⟦r₂⟧ := by
  unfold kLevelLe at h
  rw [FLevel.toRaw_eq_some_iff.mpr h₁, FLevel.toRaw_eq_some_iff.mpr h₂] at h
  simpa using h

theorem kLevelsEq_sound {ℓ m : Nat} {ls₁ ls₂ : Array FLevel}
    {rs₁ rs₂ : Fin m → RawLevel ℓ}
    (h : kLevelsEq ℓ ls₁ ls₂ = true)
    (hs₁ : ls₁.size = m) (hs₂ : ls₂.size = m)
    (hd₁ : ∀ i : Fin m, FLevel.Denotes (ls₁[i.val]'(hs₁.symm ▸ i.isLt)) (rs₁ i))
    (hd₂ : ∀ i : Fin m, FLevel.Denotes (ls₂[i.val]'(hs₂.symm ▸ i.isLt)) (rs₂ i)) :
    (fun i => (⟦rs₁ i⟧ : Level ℓ)) = fun i => ⟦rs₂ i⟧ := by
  funext i
  unfold kLevelsEq at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  have hi := h.2 i.val (by omega)
  have hget₁ : (ls₁[i.val]?.getD .zero) = ls₁[i.val]'(hs₁.symm ▸ i.isLt) := by
    simp [Array.getElem?_eq_getElem (show i.val < ls₁.size by omega)]
  have hget₂ : (ls₂[i.val]?.getD .zero) = ls₂[i.val]'(hs₂.symm ▸ i.isLt) := by
    simp [Array.getElem?_eq_getElem (show i.val < ls₂.size by omega)]
  rw [hget₁, hget₂] at hi
  exact kLevelEq_sound hi (hd₁ i) (hd₂ i)

/-! ### Flattened motive and minor indexing for inductive signatures -/

end Metalean.Checker.Value

namespace Metalean.IndSig

/-- Sum of primary constructor counts for sorts `< k`. -/
def primaryMinorOffset (ι : IndSig) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    ι.primaryMinorOffset k +
      if h : k < ι.nsorts then ι.nctors ⟨k, h⟩ else 0

/-- Offset of auxiliary sort `a`'s minors (after all primary minors). -/
def auxMinorOffset (ι : IndSig) : Nat → Nat
  | 0 => ι.primaryMinorOffset ι.nsorts
  | k + 1 =>
    ι.auxMinorOffset k +
      if h : k < ι.nnested then ι.auxNctors ⟨k, h⟩ else 0

/-- Total number of motives (primary + auxiliary). -/
def motiveCount (ι : IndSig) : Nat := ι.nsorts + ι.nnested

/-- Total number of minor premises (primary + auxiliary). -/
def minorCount (ι : IndSig) : Nat := ι.auxMinorOffset ι.nnested

/-- Flat index of motive `s : ι.SortIdx`. -/
def motiveIdx (ι : IndSig) : ι.SortIdx → Nat
  | .inl s₀ => s₀.val
  | .inr a => ι.nsorts + a.val

/-- Flat index of minor `(s, c)`. -/
def minorIdx (ι : IndSig) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) : Nat :=
  match s with
  | .inl s₀ => ι.primaryMinorOffset s₀.val + c.val
  | .inr a => ι.auxMinorOffset a.val + c.val

theorem motiveIdx_lt (ι : IndSig) (s : ι.SortIdx) : ι.motiveIdx s < ι.motiveCount := by
  cases s with
  | inl s₀ => simp only [motiveIdx, motiveCount]; omega
  | inr a => simp only [motiveIdx, motiveCount]; omega

theorem primaryMinorOffset_mono (ι : IndSig) {a b : Nat} (h : a ≤ b) :
    ι.primaryMinorOffset a ≤ ι.primaryMinorOffset b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [primaryMinorOffset]; omega

theorem auxMinorOffset_mono (ι : IndSig) {a b : Nat} (h : a ≤ b) :
    ι.auxMinorOffset a ≤ ι.auxMinorOffset b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [auxMinorOffset]; omega

theorem primaryMinorOffset_le_auxMinorOffset (ι : IndSig) (a : Nat) :
    ι.primaryMinorOffset ι.nsorts ≤ ι.auxMinorOffset a := by
  induction a with
  | zero => exact Nat.le_refl _
  | succ k ih => simp only [auxMinorOffset]; omega

/-- Encode a `SortIdx` as a raw `Sum Nat Nat`. -/
def sortIdxToSum {ι : IndSig} : ι.SortIdx → Sum Nat Nat
  | .inl s => .inl s.val
  | .inr a => .inr a.val

theorem sortIdxToSum_inj {ι : IndSig} {s₁ s₂ : ι.SortIdx}
    (h : sortIdxToSum s₁ = sortIdxToSum s₂) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> simp [sortIdxToSum, Fin.ext_iff] at h ⊢ <;> exact h

theorem minorIdx_lt (ι : IndSig) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    ι.minorIdx s c < ι.minorCount := by
  cases s with
  | inl s₀ =>
    have hc : c.val < ι.nctors s₀ := c.isLt
    have h1 : ι.primaryMinorOffset s₀.val + c.val < ι.primaryMinorOffset (s₀.val + 1) := by
      simp only [primaryMinorOffset, s₀.isLt, ↓reduceDIte, Fin.eta]
      omega
    have h2 := ι.primaryMinorOffset_mono (show s₀.val + 1 ≤ ι.nsorts by omega)
    have h3 := ι.primaryMinorOffset_le_auxMinorOffset ι.nnested
    simp only [minorIdx, minorCount]
    omega
  | inr a =>
    have hc : c.val < ι.auxNctors a := c.isLt
    have h1 : ι.auxMinorOffset a.val + c.val < ι.auxMinorOffset (a.val + 1) := by
      simp only [auxMinorOffset, a.isLt, ↓reduceDIte, Fin.eta]
      omega
    have h2 := ι.auxMinorOffset_mono (show a.val + 1 ≤ ι.nnested by omega)
    simp only [minorIdx, minorCount]
    omega

end Metalean.IndSig

namespace Metalean.Checker.Value

open Metalean.Checker.Fast (FLevel)

instance : Inhabited FLevel := ⟨.zero⟩

/-! ### Pure kernel syntax (`KExpr`, `KInductive`, `KEntry`, `KEnv`) -/

/-- Positions needed to denote and expand a `String` literal via `Expr.strLit`. -/
structure KStrPos where
  natPos : Nat
  listPos : Nat
  charPos : Nat
  charOfNatPos : Nat
  stringOfListPos : Nat
  deriving DecidableEq, Hashable, Inhabited

def hashSumNat : Sum Nat Nat → UInt64
  | .inl n => mixHash 101 (Hashable.hash n)
  | .inr n => mixHash 102 (Hashable.hash n)

/-- Pure core expression syntax for the value-based Lean kernel (de Bruijn indices). -/
inductive KExpr where
  | bvar (idx : Nat)
  | sort (l : FLevel)
  | const (pos : Nat) (ls : Array FLevel)
  /-- Unified named head (inductive, constructor, recursor, quotient) at arbitrary arity. -/
  | head (h : KHead)
  | ind (pos s : Nat) (ls : Array FLevel) (ps is : Array KExpr)
  | ctor (pos s c : Nat) (ls : Array FLevel) (ps fds recFds : Array KExpr)
  | recr (pos : Nat) (s : Sum Nat Nat) (ls : Array FLevel) (l : FLevel)
      (ps ms mins is : Array KExpr) (maj : KExpr)
  | quot (pos : Nat) (l : FLevel) (α r : KExpr)
  | quotMk (pos : Nat) (l : FLevel) (α r a : KExpr)
  | quotLift (pos : Nat) (l₁ l₂ : FLevel) (α r β f h a : KExpr)
  | quotInd (pos : Nat) (l : FLevel) (α r β f a : KExpr)
  | natLit (natPos num : Nat)
  | strLit (pos : KStrPos) (str : String)
  | proj (punitPos pos s : Nat) (fieldIdx : Sum Nat Nat) (e : KExpr)
  | app (f a : KExpr)
  | lam (t b : KExpr)
  | forallE (t b : KExpr)
  | letE (t v b : KExpr)
with
  @[computed_field] cachedHash : KExpr → UInt64
    | .bvar i => mixHash 1 (Hashable.hash i)
    | .sort l => mixHash 2 (Hashable.hash l)
    | .const p ls => mixHash 3 (mixHash (Hashable.hash p) (Hashable.hash ls))
    | .head h => mixHash 18 (Hashable.hash h)
    | .ind p s ls ps is =>
      let h := mixHash 4 (mixHash (Hashable.hash p) (mixHash (Hashable.hash s) (Hashable.hash ls)))
      let h := ps.foldl (fun acc x => mixHash acc x.cachedHash) h
      is.foldl (fun acc x => mixHash acc x.cachedHash) h
    | .ctor p s c ls ps fds rs =>
      let h := mixHash 5 (mixHash (Hashable.hash p) (mixHash (Hashable.hash s)
        (mixHash (Hashable.hash c) (Hashable.hash ls))))
      let h := ps.foldl (fun acc x => mixHash acc x.cachedHash) h
      let h := fds.foldl (fun acc x => mixHash acc x.cachedHash) h
      rs.foldl (fun acc x => mixHash acc x.cachedHash) h
    | .recr p s ls l ps ms mins is maj =>
      let h := mixHash 6 (mixHash (Hashable.hash p) (mixHash (hashSumNat s)
        (mixHash (Hashable.hash ls) (Hashable.hash l))))
      let h := ps.foldl (fun acc x => mixHash acc x.cachedHash) h
      let h := ms.foldl (fun acc x => mixHash acc x.cachedHash) h
      let h := mins.foldl (fun acc x => mixHash acc x.cachedHash) h
      let h := is.foldl (fun acc x => mixHash acc x.cachedHash) h
      mixHash h maj.cachedHash
    | .quot p l α r =>
      mixHash 7 (mixHash (Hashable.hash p) (mixHash (Hashable.hash l)
        (mixHash α.cachedHash r.cachedHash)))
    | .quotMk p l α r a =>
      mixHash 8 (mixHash (Hashable.hash p) (mixHash (Hashable.hash l)
        (mixHash α.cachedHash (mixHash r.cachedHash a.cachedHash))))
    | .quotLift p l₁ l₂ α r β f h a =>
      mixHash 9 (mixHash (Hashable.hash p) (mixHash (Hashable.hash l₁) (mixHash (Hashable.hash l₂)
        (mixHash α.cachedHash (mixHash r.cachedHash (mixHash β.cachedHash
          (mixHash f.cachedHash (mixHash h.cachedHash a.cachedHash))))))))
    | .quotInd p l α r β f a =>
      mixHash 10 (mixHash (Hashable.hash p) (mixHash (Hashable.hash l)
        (mixHash α.cachedHash (mixHash r.cachedHash (mixHash β.cachedHash
          (mixHash f.cachedHash a.cachedHash))))))
    | .natLit np n => mixHash 15 (mixHash (Hashable.hash np) (Hashable.hash n))
    | .strLit sp s => mixHash 16 (mixHash (Hashable.hash sp) (Hashable.hash s))
    | .proj pu p s fi e =>
      mixHash 17 (mixHash (Hashable.hash pu) (mixHash (Hashable.hash p)
        (mixHash (Hashable.hash s) (mixHash (hashSumNat fi) e.cachedHash))))
    | .app f a => mixHash 11 (mixHash f.cachedHash a.cachedHash)
    | .lam t b => mixHash 12 (mixHash t.cachedHash b.cachedHash)
    | .forallE t b => mixHash 13 (mixHash t.cachedHash b.cachedHash)
    | .letE t v b => mixHash 14 (mixHash t.cachedHash (mixHash v.cachedHash b.cachedHash))
  deriving Inhabited

-- Pointer-equality fast-path wrappers (same trusted `withPtrEqUnsafe` primitive as `Fast/FExpr.lean`).
@[inline]
unsafe def KExpr.withPtrEqImpl (a b : KExpr) (k : Unit → Bool) (h : a = b → k () = true) : Bool :=
  withPtrEqUnsafe a b k h

@[implemented_by KExpr.withPtrEqImpl]
def KExpr.withPtrEq (a b : KExpr) (k : Unit → Bool) (_h : a = b → k () = true) : Bool :=
  k ()

@[inline]
unsafe def KExpr.listWithPtrEqImpl (a b : List KExpr) (k : Unit → Bool)
    (h : a = b → k () = true) : Bool :=
  withPtrEqUnsafe a b k h

@[implemented_by KExpr.listWithPtrEqImpl]
def KExpr.listWithPtrEq (a b : List KExpr) (k : Unit → Bool)
    (_h : a = b → k () = true) : Bool :=
  k ()

set_option maxHeartbeats 800000 in
-- 18-constructor mutual equality block with ctorIdx-guarded reflexivity sub-proofs
mutual
def KExpr.beqRawSpec : (e₁ e₂ : KExpr) → { b : Bool // e₁ = e₂ → b = true }
  | .bvar i₁, e₂ =>
    if h : e₂.ctorIdx = 0 then match e₂, h with
      | .bvar i₂, _ => ⟨i₁ == i₂, fun h => by cases h; exact beq_self_eq_true _⟩
    else ⟨false, fun hEq => absurd (congrArg KExpr.ctorIdx hEq).symm h⟩
  | .sort l₁, e₂ =>
    if h : e₂.ctorIdx = 1 then match e₂, h with
      | .sort l₂, _ => ⟨l₁ == l₂, fun h => by cases h; exact beq_self_eq_true _⟩
    else ⟨false, fun hEq => absurd (congrArg KExpr.ctorIdx hEq).symm h⟩
  | .const p₁ ls₁, e₂ =>
    if h : e₂.ctorIdx = 2 then match e₂, h with
      | .const p₂ ls₂, _ =>
        ⟨p₁ == p₂ && ls₁ == ls₂, fun h => by cases h; simp only [beq_self_eq_true, Bool.and_true]⟩
    else ⟨false, fun hEq => absurd (congrArg KExpr.ctorIdx hEq).symm h⟩
  | .head h₁, e₂ =>
    if h : e₂.ctorIdx = 3 then match e₂, h with
      | .head h₂, _ => ⟨h₁ == h₂, fun h => by cases h; exact beq_self_eq_true _⟩
    else ⟨false, fun hEq => absurd (congrArg KExpr.ctorIdx hEq).symm h⟩
  | .ind p₁ s₁ ls₁ ps₁ is₁, e₂ =>
    if h : e₂.ctorIdx = 4 then match e₂, h with
      | .ind p₂ s₂ ls₂ ps₂ is₂, _ =>
        ⟨p₁ == p₂ && s₁ == s₂ && ls₁ == ls₂ &&
          (KExpr.beqArrSpec ps₁ ps₂).1 && (KExpr.beqArrSpec is₁ is₂).1,
         fun h => by
           cases h
           simp only [beq_self_eq_true, (KExpr.beqArrSpec ps₁ ps₁).2 rfl,
             (KExpr.beqArrSpec is₁ is₁).2 rfl, Bool.and_true]⟩
    else ⟨false, fun hEq => absurd (congrArg KExpr.ctorIdx hEq).symm h⟩
  | .ctor p₁ s₁ c₁ ls₁ ps₁ fds₁ rs₁, e₂ =>
    if h : e₂.ctorIdx = 5 then match e₂, h with
      | .ctor p₂ s₂ c₂ ls₂ ps₂ fds₂ rs₂, _ =>
        ⟨p₁ == p₂ && s₁ == s₂ && c₁ == c₂ && ls₁ == ls₂ &&
          (KExpr.beqArrSpec ps₁ ps₂).1 && (KExpr.beqArrSpec fds₁ fds₂).1 && (KExpr.beqArrSpec rs₁ rs₂).1,
         fun h => by
           cases h
           simp only [beq_self_eq_true, (KExpr.beqArrSpec ps₁ ps₁).2 rfl,
             (KExpr.beqArrSpec fds₁ fds₁).2 rfl, (KExpr.beqArrSpec rs₁ rs₁).2 rfl, Bool.and_true]⟩
    else ⟨false, fun hEq => absurd (congrArg KExpr.ctorIdx hEq).symm h⟩
  | .recr p₁ s₁ ls₁ l₁ ps₁ ms₁ mins₁ is₁ maj₁, e₂ =>
    if h : e₂.ctorIdx = 6 then match e₂, h with
      | .recr p₂ s₂ ls₂ l₂ ps₂ ms₂ mins₂ is₂ maj₂, _ =>
        ⟨p₁ == p₂ && s₁ == s₂ && ls₁ == ls₂ && l₁ == l₂ &&
          (KExpr.beqArrSpec ps₁ ps₂).1 && (KExpr.beqArrSpec ms₁ ms₂).1 &&
          (KExpr.beqArrSpec mins₁ mins₂).1 && (KExpr.beqArrSpec is₁ is₂).1 && (KExpr.beqSpec maj₁ maj₂).1,
         fun h => by
           cases h
           simp only [beq_self_eq_true, (KExpr.beqArrSpec ps₁ ps₁).2 rfl,
             (KExpr.beqArrSpec ms₁ ms₁).2 rfl, (KExpr.beqArrSpec mins₁ mins₁).2 rfl,
             (KExpr.beqArrSpec is₁ is₁).2 rfl, (KExpr.beqSpec maj₁ maj₁).2 rfl, Bool.and_true]⟩
    else ⟨false, fun hEq => absurd (congrArg KExpr.ctorIdx hEq).symm h⟩
  | .quot p₁ l₁ α₁ r₁, e₂ =>
    if h : e₂.ctorIdx = 7 then match e₂, h with
      | .quot p₂ l₂ α₂ r₂, _ =>
        ⟨p₁ == p₂ && l₁ == l₂ && (KExpr.beqSpec α₁ α₂).1 && (KExpr.beqSpec r₁ r₂).1,
         fun h => by
           cases h
           simp only [beq_self_eq_true, (KExpr.beqSpec α₁ α₁).2 rfl,
             (KExpr.beqSpec r₁ r₁).2 rfl, Bool.and_true]⟩
    else ⟨false, fun hEq => absurd (congrArg KExpr.ctorIdx hEq).symm h⟩
  | .quotMk p₁ l₁ α₁ r₁ a₁, e₂ =>
    if h : e₂.ctorIdx = 8 then match e₂, h with
      | .quotMk p₂ l₂ α₂ r₂ a₂, _ =>
        ⟨p₁ == p₂ && l₁ == l₂ && (KExpr.beqSpec α₁ α₂).1 && (KExpr.beqSpec r₁ r₂).1 && (KExpr.beqSpec a₁ a₂).1,
         fun h => by
           cases h
           simp only [beq_self_eq_true, (KExpr.beqSpec α₁ α₁).2 rfl,
             (KExpr.beqSpec r₁ r₁).2 rfl, (KExpr.beqSpec a₁ a₁).2 rfl, Bool.and_true]⟩
    else ⟨false, fun hEq => absurd (congrArg KExpr.ctorIdx hEq).symm h⟩
  | .quotLift p₁ l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁, e₂ =>
    if h : e₂.ctorIdx = 9 then match e₂, h with
      | .quotLift p₂ l₁' l₂' α₂ r₂ β₂ f₂ h₂ a₂, _ =>
        ⟨p₁ == p₂ && l₁ == l₁' && l₂ == l₂' && (KExpr.beqSpec α₁ α₂).1 && (KExpr.beqSpec r₁ r₂).1 &&
          (KExpr.beqSpec β₁ β₂).1 && (KExpr.beqSpec f₁ f₂).1 && (KExpr.beqSpec h₁ h₂).1 && (KExpr.beqSpec a₁ a₂).1,
         fun h => by
           cases h
           simp only [beq_self_eq_true, (KExpr.beqSpec α₁ α₁).2 rfl,
             (KExpr.beqSpec r₁ r₁).2 rfl, (KExpr.beqSpec β₁ β₁).2 rfl,
             (KExpr.beqSpec f₁ f₁).2 rfl, (KExpr.beqSpec h₁ h₁).2 rfl,
             (KExpr.beqSpec a₁ a₁).2 rfl, Bool.and_true]⟩
    else ⟨false, fun hEq => absurd (congrArg KExpr.ctorIdx hEq).symm h⟩
  | .quotInd p₁ l₁ α₁ r₁ β₁ f₁ a₁, e₂ =>
    if h : e₂.ctorIdx = 10 then match e₂, h with
      | .quotInd p₂ l₂ α₂ r₂ β₂ f₂ a₂, _ =>
        ⟨p₁ == p₂ && l₁ == l₂ && (KExpr.beqSpec α₁ α₂).1 && (KExpr.beqSpec r₁ r₂).1 &&
          (KExpr.beqSpec β₁ β₂).1 && (KExpr.beqSpec f₁ f₂).1 && (KExpr.beqSpec a₁ a₂).1,
         fun h => by
           cases h
           simp only [beq_self_eq_true, (KExpr.beqSpec α₁ α₁).2 rfl,
             (KExpr.beqSpec r₁ r₁).2 rfl, (KExpr.beqSpec β₁ β₁).2 rfl,
             (KExpr.beqSpec f₁ f₁).2 rfl, (KExpr.beqSpec a₁ a₁).2 rfl, Bool.and_true]⟩
    else ⟨false, fun hEq => absurd (congrArg KExpr.ctorIdx hEq).symm h⟩
  | .natLit np₁ n₁, e₂ =>
    if h : e₂.ctorIdx = 11 then match e₂, h with
      | .natLit np₂ n₂, _ =>
        ⟨np₁ == np₂ && n₁ == n₂, fun h => by cases h; simp only [beq_self_eq_true, Bool.and_true]⟩
    else ⟨false, fun hEq => absurd (congrArg KExpr.ctorIdx hEq).symm h⟩
  | .strLit sp₁ s₁, e₂ =>
    if h : e₂.ctorIdx = 12 then match e₂, h with
      | .strLit sp₂ s₂, _ =>
        ⟨sp₁ == sp₂ && s₁ == s₂, fun h => by cases h; simp only [beq_self_eq_true, Bool.and_true]⟩
    else ⟨false, fun hEq => absurd (congrArg KExpr.ctorIdx hEq).symm h⟩
  | .proj pu₁ p₁ s₁ fi₁ e₁, e₂ =>
    if h : e₂.ctorIdx = 13 then match e₂, h with
      | .proj pu₂ p₂ s₂ fi₂ e₂, _ =>
        ⟨pu₁ == pu₂ && p₁ == p₂ && s₁ == s₂ && fi₁ == fi₂ && (KExpr.beqSpec e₁ e₂).1,
         fun h => by
           cases h
           simp only [beq_self_eq_true, (KExpr.beqSpec e₁ e₁).2 rfl, Bool.and_true]⟩
    else ⟨false, fun hEq => absurd (congrArg KExpr.ctorIdx hEq).symm h⟩
  | .app f₁ a₁, e₂ =>
    if h : e₂.ctorIdx = 14 then match e₂, h with
      | .app f₂ a₂, _ =>
        ⟨(KExpr.beqSpec f₁ f₂).1 && (KExpr.beqSpec a₁ a₂).1,
         fun h => by
           cases h
           simp only [(KExpr.beqSpec f₁ f₁).2 rfl, (KExpr.beqSpec a₁ a₁).2 rfl, Bool.and_true]⟩
    else ⟨false, fun hEq => absurd (congrArg KExpr.ctorIdx hEq).symm h⟩
  | .lam t₁ b₁, e₂ =>
    if h : e₂.ctorIdx = 15 then match e₂, h with
      | .lam t₂ b₂, _ =>
        ⟨(KExpr.beqSpec t₁ t₂).1 && (KExpr.beqSpec b₁ b₂).1,
         fun h => by
           cases h
           simp only [(KExpr.beqSpec t₁ t₁).2 rfl, (KExpr.beqSpec b₁ b₁).2 rfl, Bool.and_true]⟩
    else ⟨false, fun hEq => absurd (congrArg KExpr.ctorIdx hEq).symm h⟩
  | .forallE t₁ b₁, e₂ =>
    if h : e₂.ctorIdx = 16 then match e₂, h with
      | .forallE t₂ b₂, _ =>
        ⟨(KExpr.beqSpec t₁ t₂).1 && (KExpr.beqSpec b₁ b₂).1,
         fun h => by
           cases h
           simp only [(KExpr.beqSpec t₁ t₁).2 rfl, (KExpr.beqSpec b₁ b₁).2 rfl, Bool.and_true]⟩
    else ⟨false, fun hEq => absurd (congrArg KExpr.ctorIdx hEq).symm h⟩
  | .letE t₁ v₁ b₁, e₂ =>
    if h : e₂.ctorIdx = 17 then match e₂, h with
      | .letE t₂ v₂ b₂, _ =>
        ⟨(KExpr.beqSpec t₁ t₂).1 && (KExpr.beqSpec v₁ v₂).1 && (KExpr.beqSpec b₁ b₂).1,
         fun h => by
           cases h
           simp only [(KExpr.beqSpec t₁ t₁).2 rfl, (KExpr.beqSpec v₁ v₁).2 rfl,
             (KExpr.beqSpec b₁ b₁).2 rfl, Bool.and_true]⟩
    else ⟨false, fun hEq => absurd (congrArg KExpr.ctorIdx hEq).symm h⟩
termination_by e₁ _ => (sizeOf e₁, 0)

def KExpr.beqSpec (e₁ e₂ : KExpr) : { b : Bool // e₁ = e₂ → b = true } :=
  ⟨KExpr.withPtrEq e₁ e₂ (fun () => e₁.cachedHash == e₂.cachedHash && (KExpr.beqRawSpec e₁ e₂).1)
    (fun h => by cases h; rw [beq_self_eq_true, (KExpr.beqRawSpec e₁ e₁).2 rfl]; rfl),
   fun h => by
     cases h
     change (e₁.cachedHash == e₁.cachedHash && (KExpr.beqRawSpec e₁ e₁).1) = true
     rw [beq_self_eq_true, (KExpr.beqRawSpec e₁ e₁).2 rfl]; rfl⟩
termination_by (sizeOf e₁, 1)

def KExpr.beqListSpec : (xs ys : List KExpr) → { b : Bool // xs = ys → b = true }
  | [], [] => ⟨true, fun _ => rfl⟩
  | [], _ :: _ => ⟨false, fun h => by cases h⟩
  | _ :: _, [] => ⟨false, fun h => by cases h⟩
  | x :: xs, y :: ys =>
    ⟨KExpr.listWithPtrEq (x :: xs) (y :: ys)
      (fun () => (KExpr.beqSpec x y).1 && (KExpr.beqListSpec xs ys).1)
      (fun h => by cases h; rw [(KExpr.beqSpec x x).2 rfl, (KExpr.beqListSpec xs xs).2 rfl]; rfl),
     fun h => by
       cases h
       change ((KExpr.beqSpec x x).1 && (KExpr.beqListSpec xs xs).1) = true
       rw [(KExpr.beqSpec x x).2 rfl, (KExpr.beqListSpec xs xs).2 rfl]; rfl⟩
termination_by xs _ => (sizeOf xs, 2)

def KExpr.beqArrSpec : (xs ys : Array KExpr) → { b : Bool // xs = ys → b = true }
  | ⟨xs⟩, ⟨ys⟩ =>
    ⟨(KExpr.beqListSpec xs ys).1, fun h => by cases h; exact (KExpr.beqListSpec xs xs).2 rfl⟩
termination_by xs _ => (sizeOf xs, 3)
end

@[inline] def KExpr.beq (e₁ e₂ : KExpr) : Bool := (KExpr.beqSpec e₁ e₂).1
@[inline] def KExpr.beqList (xs ys : List KExpr) : Bool := (KExpr.beqListSpec xs ys).1
@[inline] def KExpr.beqArr (xs ys : Array KExpr) : Bool := (KExpr.beqArrSpec xs ys).1

theorem KExpr.beq_refl (e : KExpr) : KExpr.beq e e = true := (KExpr.beqSpec e e).2 rfl
theorem KExpr.beqList_refl (xs : List KExpr) : KExpr.beqList xs xs = true := (KExpr.beqListSpec xs xs).2 rfl
theorem KExpr.beqArr_refl (xs : Array KExpr) : KExpr.beqArr xs xs = true := (KExpr.beqArrSpec xs xs).2 rfl

instance : BEq KExpr := ⟨KExpr.beq⟩

mutual
theorem KExpr.eq_of_beqRawSpec : ∀ {e₁ e₂ : KExpr}, (KExpr.beqRawSpec e₁ e₂).1 = true → e₁ = e₂
  | e₁, e₂, h => by
    cases e₁ <;> cases e₂ <;>
      simp only [KExpr.beqRawSpec, KExpr.ctorIdx, Nat.reduceEqDiff, ↓reduceDIte,
        Bool.and_eq_true, beq_iff_eq] at h <;>
      try exact absurd h (by decide)
    · rw [h]
    · rw [h]
    · rw [h.1, h.2]
    · rw [h]
    · obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hps⟩, his⟩ := h
      rw [KExpr.eq_of_beqArrSpec hps, KExpr.eq_of_beqArrSpec his]
    · obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hps⟩, hfds⟩, hrs⟩ := h
      rw [KExpr.eq_of_beqArrSpec hps, KExpr.eq_of_beqArrSpec hfds, KExpr.eq_of_beqArrSpec hrs]
    · obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hps⟩, hms⟩, hmins⟩, his⟩, hmaj⟩ := h
      rw [KExpr.eq_of_beqArrSpec hps, KExpr.eq_of_beqArrSpec hms,
        KExpr.eq_of_beqArrSpec hmins, KExpr.eq_of_beqArrSpec his, KExpr.eq_of_beqSpec hmaj]
    · obtain ⟨⟨⟨rfl, rfl⟩, hα⟩, hr⟩ := h
      rw [KExpr.eq_of_beqSpec hα, KExpr.eq_of_beqSpec hr]
    · obtain ⟨⟨⟨⟨rfl, rfl⟩, hα⟩, hr⟩, ha⟩ := h
      rw [KExpr.eq_of_beqSpec hα, KExpr.eq_of_beqSpec hr, KExpr.eq_of_beqSpec ha]
    · obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hα⟩, hr⟩, hβ⟩, hf⟩, hh⟩, ha⟩ := h
      rw [KExpr.eq_of_beqSpec hα, KExpr.eq_of_beqSpec hr, KExpr.eq_of_beqSpec hβ,
        KExpr.eq_of_beqSpec hf, KExpr.eq_of_beqSpec hh, KExpr.eq_of_beqSpec ha]
    · obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hα⟩, hr⟩, hβ⟩, hf⟩, ha⟩ := h
      rw [KExpr.eq_of_beqSpec hα, KExpr.eq_of_beqSpec hr, KExpr.eq_of_beqSpec hβ,
        KExpr.eq_of_beqSpec hf, KExpr.eq_of_beqSpec ha]
    · rw [h.1, h.2]
    · rw [h.1, h.2]
    · obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, he⟩ := h
      rw [KExpr.eq_of_beqSpec he]
    · rw [KExpr.eq_of_beqSpec h.1, KExpr.eq_of_beqSpec h.2]
    · rw [KExpr.eq_of_beqSpec h.1, KExpr.eq_of_beqSpec h.2]
    · rw [KExpr.eq_of_beqSpec h.1, KExpr.eq_of_beqSpec h.2]
    · rw [KExpr.eq_of_beqSpec h.1.1, KExpr.eq_of_beqSpec h.1.2, KExpr.eq_of_beqSpec h.2]
termination_by e₁ _ _ => (sizeOf e₁, 0)

theorem KExpr.eq_of_beqSpec : ∀ {e₁ e₂ : KExpr}, (KExpr.beqSpec e₁ e₂).1 = true → e₁ = e₂
  | e₁, e₂, h => by
    simp only [KExpr.beqSpec, KExpr.withPtrEq, Bool.and_eq_true] at h
    exact KExpr.eq_of_beqRawSpec h.2
termination_by e₁ _ _ => (sizeOf e₁, 1)

theorem KExpr.eq_of_beqListSpec : ∀ {xs ys : List KExpr}, (KExpr.beqListSpec xs ys).1 = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [KExpr.beqListSpec, KExpr.listWithPtrEq, Bool.and_eq_true] at h
    rw [KExpr.eq_of_beqSpec h.1, KExpr.eq_of_beqListSpec h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [KExpr.beqListSpec] at h
termination_by xs _ _ => (sizeOf xs, 2)

theorem KExpr.eq_of_beqArrSpec : ∀ {xs ys : Array KExpr}, (KExpr.beqArrSpec xs ys).1 = true → xs = ys
  | ⟨_⟩, ⟨_⟩, h => congrArg Array.mk (KExpr.eq_of_beqListSpec (by simpa [KExpr.beqArrSpec] using h))
termination_by xs _ _ => (sizeOf xs, 3)
end

theorem KExpr.eq_of_beq {e₁ e₂ : KExpr} (h : KExpr.beq e₁ e₂ = true) : e₁ = e₂ :=
  KExpr.eq_of_beqSpec h

theorem KExpr.eq_of_beqList {xs ys : List KExpr} (h : KExpr.beqList xs ys = true) : xs = ys :=
  KExpr.eq_of_beqListSpec h

theorem KExpr.eq_of_beqArr {xs ys : Array KExpr} (h : KExpr.beqArr xs ys = true) : xs = ys :=
  KExpr.eq_of_beqArrSpec h

/-- Pure check that a `KExpr` contains no generalized `.proj` subterm. -/
def KExpr.noProj : KExpr → Bool
  | .bvar _ | .sort _ | .const _ _ | .head _ | .natLit _ _ | .strLit _ _ => true
  | .proj .. => false
  | .ind _ _ _ ps is =>
    (ps.attach.all fun ⟨e, _⟩ => e.noProj) && (is.attach.all fun ⟨e, _⟩ => e.noProj)
  | .ctor _ _ _ _ ps fds rs =>
    (ps.attach.all fun ⟨e, _⟩ => e.noProj) &&
      (fds.attach.all fun ⟨e, _⟩ => e.noProj) &&
      (rs.attach.all fun ⟨e, _⟩ => e.noProj)
  | .recr _ _ _ _ ps ms mins is maj =>
    (ps.attach.all fun ⟨e, _⟩ => e.noProj) &&
      (ms.attach.all fun ⟨e, _⟩ => e.noProj) &&
      (mins.attach.all fun ⟨e, _⟩ => e.noProj) &&
      (is.attach.all fun ⟨e, _⟩ => e.noProj) &&
      maj.noProj
  | .quot _ _ α r => α.noProj && r.noProj
  | .quotMk _ _ α r a => α.noProj && r.noProj && a.noProj
  | .quotLift _ _ _ α r β f h a =>
    α.noProj && r.noProj && β.noProj && f.noProj && h.noProj && a.noProj
  | .quotInd _ _ α r β f a =>
    α.noProj && r.noProj && β.noProj && f.noProj && a.noProj
  | .app f a => f.noProj && a.noProj
  | .lam t b => t.noProj && b.noProj
  | .forallE t b => t.noProj && b.noProj
  | .letE t v b => t.noProj && v.noProj && b.noProj
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := Array.sizeOf_lt_of_mem ‹_›; omega)

/-- Pure check whether free de Bruijn index `idx` occurs in `e : KExpr`. -/
def KExpr.mentions (idx : Nat) : KExpr → Bool
  | .bvar i => i == idx
  | .sort _ | .const _ _ | .head _ | .natLit _ _ | .strLit _ _ => false
  | .proj _ _ _ _ e => e.mentions idx
  | .ind _ _ _ ps is =>
    (ps.attach.any fun ⟨e, _⟩ => e.mentions idx) || (is.attach.any fun ⟨e, _⟩ => e.mentions idx)
  | .ctor _ _ _ _ ps fds rs =>
    (ps.attach.any fun ⟨e, _⟩ => e.mentions idx) ||
      (fds.attach.any fun ⟨e, _⟩ => e.mentions idx) ||
      (rs.attach.any fun ⟨e, _⟩ => e.mentions idx)
  | .recr _ _ _ _ ps ms mins is maj =>
    (ps.attach.any fun ⟨e, _⟩ => e.mentions idx) ||
      (ms.attach.any fun ⟨e, _⟩ => e.mentions idx) ||
      (mins.attach.any fun ⟨e, _⟩ => e.mentions idx) ||
      (is.attach.any fun ⟨e, _⟩ => e.mentions idx) ||
      maj.mentions idx
  | .quot _ _ α r => α.mentions idx || r.mentions idx
  | .quotMk _ _ α r a => α.mentions idx || r.mentions idx || a.mentions idx
  | .quotLift _ _ _ α r β f h a =>
    α.mentions idx || r.mentions idx || β.mentions idx ||
      f.mentions idx || h.mentions idx || a.mentions idx
  | .quotInd _ _ α r β f a =>
    α.mentions idx || r.mentions idx || β.mentions idx || f.mentions idx || a.mentions idx
  | .app f a => f.mentions idx || a.mentions idx
  | .lam t b => t.mentions idx || b.mentions (idx + 1)
  | .forallE t b => t.mentions idx || b.mentions (idx + 1)
  | .letE t v b => t.mentions idx || v.mentions idx || b.mentions (idx + 1)
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := Array.sizeOf_lt_of_mem ‹_›; omega)

/-- Ordinary field in a kernel inductive block. -/
structure KField where
  type : KExpr
  level : FLevel

instance : Inhabited KField := ⟨⟨.bvar 0, .zero⟩⟩

/-- Recursive field in a kernel inductive block. -/
structure KRecField where
  target : Sum Nat Nat
  tele : Array KExpr
  indices : Array KExpr

instance : Inhabited KRecField := ⟨⟨.inl 0, #[], #[]⟩⟩

/-- Primary constructor in a kernel inductive block. -/
structure KCtor where
  ordinary : Array KField
  recursive : Array KRecField
  targetIndices : Array KExpr

instance : Inhabited KCtor := ⟨⟨#[], #[], #[]⟩⟩

/-- Auxiliary constructor IH-slot metadata for a nested container view. -/
structure KAuxCtor where
  ctorNfields : Nat
  ctorNrecFields : Nat
  ihFieldPos : Array Nat
  ihTarget : Array (Sum Nat Nat)
  ihTele : Array (Array KExpr)
  ihIndices : Array (Array KExpr)

instance : Inhabited KAuxCtor := ⟨⟨0, 0, #[], #[], #[], #[]⟩⟩

/-- Auxiliary sort (nested container view) in a kernel inductive block. -/
structure KAuxSort where
  containerPos : Nat
  sort : Nat
  nindices : Nat
  levels : Array FLevel
  params : Array KExpr
  ctors : Array KAuxCtor

instance : Inhabited KAuxSort := ⟨⟨0, 0, 0, #[], #[], #[]⟩⟩

/-- Pure kernel inductive block supporting both primary and nested auxiliary sorts. -/
structure KInductive where
  nlevels : Nat
  params : Array KExpr
  indices : Array (Array KExpr)
  level : FLevel
  ctors : Array (Array KCtor)
  auxSorts : Array KAuxSort

instance : Inhabited KInductive := ⟨⟨0, #[], #[], .zero, #[], #[]⟩⟩

namespace KInductive

def nsorts (I : KInductive) : Nat := I.ctors.size
def nnested (I : KInductive) : Nat := I.auxSorts.size
def motiveCount (I : KInductive) : Nat := I.nsorts + I.nnested

def motiveIdx (I : KInductive) : Sum Nat Nat → Nat
  | .inl s => s
  | .inr a => I.nsorts + a

def primaryMinorOffset (I : KInductive) : Nat → Nat
  | 0 => 0
  | k + 1 => I.primaryMinorOffset k + (I.ctors[k]?.map Array.size |>.getD 0)

def auxMinorOffset (I : KInductive) : Nat → Nat
  | 0 => I.primaryMinorOffset I.nsorts
  | k + 1 => I.auxMinorOffset k + (I.auxSorts[k]?.map (·.ctors.size) |>.getD 0)

def minorCount (I : KInductive) : Nat := I.auxMinorOffset I.nnested

def minorIdx (I : KInductive) : Sum Nat Nat → Nat → Nat
  | .inl s, c => I.primaryMinorOffset s + c
  | .inr a, c => I.auxMinorOffset a + c

/-- Pure decidable check of `Inductive.IsStructure` (including `no_nested` and `projectable`). -/
def isStructure (I : KInductive) : Bool :=
  if h1 : I.ctors.size = 1 then
    if h2 : I.indices.size = 1 then
      if h3 : I.auxSorts.size = 0 then
        if h4 : I.indices[0].size = 0 then
          if h5 : I.ctors[0].size = 1 then
            let c := I.ctors[0][0]
            c.recursive.isEmpty &&
              c.ordinary.all fun f => kLevelLe I.nlevels f.level (.imax f.level I.level)
          else false
        else false
      else false
    else false
  else false

/-- Stock K-like inductive flag: single primary sort, no nested views,
single zero-field constructor in `Prop`. -/
def isK (I : KInductive) : Bool :=
  I.ctors.size == 1 && I.auxSorts.isEmpty &&
    kLevelEq I.nlevels I.level .zero &&
    match I.ctors[0]? with
    | some cs => cs.size == 1 &&
      match cs[0]? with
      | some c => c.ordinary.isEmpty && c.recursive.isEmpty
      | none => false
    | none => false

/-- Pure decidable check of `Inductive.Subsingleton`. -/
def isSubsingleton (I : KInductive) : Bool :=
  I.auxSorts.isEmpty &&
    I.ctors.all fun cs =>
      cs.size ≤ 1 &&
        cs.all fun c =>
          (c.recursive.isEmpty || kLevelEq I.nlevels I.level .zero) &&
            (List.range c.ordinary.size).all fun f =>
              let fd := c.ordinary[f]?.getD default
              kLevelEq I.nlevels fd.level .zero ||
                c.targetIndices.any fun ti =>
                  match ti with
                  | .bvar idx => idx == c.ordinary.size - 1 - f
                  | _ => false

/-- Pure decidable check of `Inductive.RecAllowed ls l` at level scope `ℓ`. -/
def recAllowed (I : KInductive) (ℓ : Nat) (ls : Array FLevel) (l : FLevel) : Bool :=
  if kLevelEq ℓ l .zero then true
  else if kLevelLe ℓ l (.imax l (I.level.inst ls)) then true
  else I.isSubsingleton

end KInductive

/-- Pure environment entry in the value-based kernel.
Keeps `theorem` (statement in `Prop`) distinct from `opaque` (statement in any `Sort u`). -/
inductive KEntry where
  | axiom (nlevels : Nat) (ty : KExpr)
  | theorem (nlevels : Nat) (ty : KExpr)
  | opaque (nlevels : Nat) (ty : KExpr)
  | def (nlevels : Nat) (ty val : KExpr) (height : Nat)
  | inductive (I : KInductive)
  | quot (eqPos : Nat)
  deriving Inhabited

/-- Pure kernel environment (array of entries indexed by position `pos`). -/
abbrev KEnv := Array KEntry

/-- Observable list of admitted axioms in `kE`: `(position, nlevels, type)` for every `.axiom` entry. -/
def KEnv.admittedAxioms (kE : KEnv) : List (Nat × Nat × KExpr) :=
  (List.range kE.size).filterMap fun pos =>
    match (kE[pos]? : Option KEntry) with
    | some (.axiom nlevels ty) => some (pos, nlevels, ty)
    | _ => none

/-! ### Denotation of `KExpr`, `KInductive`, and `KEnv` into Metalean's syntax -/

/-- Denotation of a pure kernel expression `KExpr` into `Expr ζ ℓ k`.
`bvar idx` (with `idx < k`) denotes `Expr.var ⟨k - 1 - idx, _⟩`. -/
inductive KExpr.Denotes {ζ : Sigs} (E : Env ζ) (ℓ : Nat) :
    (k : Nat) → KExpr → Expr ζ ℓ k → Prop where
  | bvar {k idx : Nat} (h : idx < k) :
      KExpr.Denotes E ℓ k (.bvar idx) (.var ⟨k - 1 - idx, by omega⟩)
  | sort {k : Nat} {fl : FLevel} {rl : RawLevel ℓ} :
      FLevel.Denotes fl rl →
      KExpr.Denotes E ℓ k (.sort fl) (.sort ⟦rl⟧)
  | const {k pos nlevels : Nat} {kind : ConstKind} {η : Head ζ (.const kind nlevels)}
      {fls : Array FLevel} {rls : Fin nlevels → RawLevel ℓ} :
      ζ.lookup pos = some ⟨.const kind nlevels, η⟩ →
      (hsz : fls.size = nlevels) →
      (∀ j : Fin nlevels, FLevel.Denotes (fls[j.val]'(hsz.symm ▸ j.isLt)) (rls j)) →
      KExpr.Denotes E ℓ k (.const pos fls) (.const η fun j => ⟦rls j⟧)
  | head {k : Nat} {h : KHead} {H : HeadSpec ζ ℓ} :
      KHead.Denotes E ℓ h H →
      KExpr.Denotes E ℓ k (.head h) H.term.wkClosed
  | ind {k pos s : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
      {fls : Array FLevel} {fps fis : Array KExpr}
      {rls : Fin ι.nlevels → RawLevel ℓ}
      {ps' : Fin ι.nparams → Expr ζ ℓ k}
      (hs : s < ι.nsorts)
      {is' : Fin (ι.nindices ⟨s, hs⟩) → Expr ζ ℓ k} :
      ζ.lookup pos = some ⟨.inductive ι, η⟩ →
      (hls : fls.size = ι.nlevels) →
      (∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) →
      (hps : fps.size = ι.nparams) →
      (∀ p : Fin ι.nparams, KExpr.Denotes E ℓ k (fps[p.val]'(hps.symm ▸ p.isLt)) (ps' p)) →
      (his : fis.size = ι.nindices ⟨s, hs⟩) →
      (∀ i : Fin (ι.nindices ⟨s, hs⟩),
        KExpr.Denotes E ℓ k (fis[i.val]'(his.symm ▸ i.isLt)) (is' i)) →
      KExpr.Denotes E ℓ k (.ind pos s fls fps fis) (.ind η ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' is')
  | ctor {k pos s c : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
      {fls : Array FLevel} {fps ffds frecFds : Array KExpr}
      {rls : Fin ι.nlevels → RawLevel ℓ}
      {ps' : Fin ι.nparams → Expr ζ ℓ k}
      (hs : s < ι.nsorts) (hc : c < ι.nctors ⟨s, hs⟩)
      {fds' : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields → Expr ζ ℓ k}
      {recFds' : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields → Expr ζ ℓ k} :
      ζ.lookup pos = some ⟨.inductive ι, η⟩ →
      (hls : fls.size = ι.nlevels) →
      (∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) →
      (hps : fps.size = ι.nparams) →
      (∀ p : Fin ι.nparams, KExpr.Denotes E ℓ k (fps[p.val]'(hps.symm ▸ p.isLt)) (ps' p)) →
      (hfds : ffds.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields) →
      (∀ f : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields,
        KExpr.Denotes E ℓ k (ffds[f.val]'(hfds.symm ▸ f.isLt)) (fds' f)) →
      (hrec : frecFds.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields) →
      (∀ f : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields,
        KExpr.Denotes E ℓ k (frecFds[f.val]'(hrec.symm ▸ f.isLt)) (recFds' f)) →
      KExpr.Denotes E ℓ k (.ctor pos s c fls fps ffds frecFds)
        (.ctor η ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦rls j⟧) ps' fds' recFds')
  | recr {k pos : Nat} {sNat : Sum Nat Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
      {s : ι.SortIdx} {fls : Array FLevel} {fl : FLevel}
      {fps fms fmins fis : Array KExpr} {fmaj : KExpr}
      {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
      {ps' : Fin ι.nparams → Expr ζ ℓ k}
      {ms' : ι.SortIdx → Expr ζ ℓ k}
      {mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ k}
      {is' : Fin (ι.allNindices s) → Expr ζ ℓ k}
      {maj' : Expr ζ ℓ k} :
      ζ.lookup pos = some ⟨.inductive ι, η⟩ →
      sNat = IndSig.sortIdxToSum s →
      (hls : fls.size = ι.nlevels) →
      (∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) →
      FLevel.Denotes fl rl →
      (hps : fps.size = ι.nparams) →
      (∀ p : Fin ι.nparams, KExpr.Denotes E ℓ k (fps[p.val]'(hps.symm ▸ p.isLt)) (ps' p)) →
      (hms : fms.size = ι.motiveCount) →
      (∀ t : ι.SortIdx,
        KExpr.Denotes E ℓ k (fms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) (ms' t)) →
      (hmins : fmins.size = ι.minorCount) →
      (∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
        KExpr.Denotes E ℓ k (fmins[ι.minorIdx t c]'(hmins.symm ▸ ι.minorIdx_lt t c)) (mins' t c)) →
      (his : fis.size = ι.allNindices s) →
      (∀ i : Fin (ι.allNindices s),
        KExpr.Denotes E ℓ k (fis[i.val]'(his.symm ▸ i.isLt)) (is' i)) →
      KExpr.Denotes E ℓ k fmaj maj' →
      KExpr.Denotes E ℓ k (.recr pos sNat fls fl fps fms fmins fis fmaj)
        (.recr η s (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj')
  | quot {k pos : Nat} {η : Head ζ .quot} {fl : FLevel} {rl : RawLevel ℓ}
      {fα fr : KExpr} {α' r' : Expr ζ ℓ k} :
      ζ.lookup pos = some ⟨.quot, η⟩ →
      FLevel.Denotes fl rl →
      KExpr.Denotes E ℓ k fα α' →
      KExpr.Denotes E ℓ k fr r' →
      KExpr.Denotes E ℓ k (.quot pos fl fα fr) (.quot η ⟦rl⟧ α' r')
  | quotMk {k pos : Nat} {η : Head ζ .quot} {fl : FLevel} {rl : RawLevel ℓ}
      {fα fr fa : KExpr} {α' r' a' : Expr ζ ℓ k} :
      ζ.lookup pos = some ⟨.quot, η⟩ →
      FLevel.Denotes fl rl →
      KExpr.Denotes E ℓ k fα α' →
      KExpr.Denotes E ℓ k fr r' →
      KExpr.Denotes E ℓ k fa a' →
      KExpr.Denotes E ℓ k (.quotMk pos fl fα fr fa) (.quotMk η ⟦rl⟧ α' r' a')
  | quotLift {k pos : Nat} {η : Head ζ .quot} {fl₁ fl₂ : FLevel} {rl₁ rl₂ : RawLevel ℓ}
      {fα fr fβ ff fh fa : KExpr} {α' r' β' f' h' a' : Expr ζ ℓ k} :
      ζ.lookup pos = some ⟨.quot, η⟩ →
      FLevel.Denotes fl₁ rl₁ →
      FLevel.Denotes fl₂ rl₂ →
      KExpr.Denotes E ℓ k fα α' →
      KExpr.Denotes E ℓ k fr r' →
      KExpr.Denotes E ℓ k fβ β' →
      KExpr.Denotes E ℓ k ff f' →
      KExpr.Denotes E ℓ k fh h' →
      KExpr.Denotes E ℓ k fa a' →
      KExpr.Denotes E ℓ k (.quotLift pos fl₁ fl₂ fα fr fβ ff fh fa)
        (.quotLift η ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h' a')
  | quotInd {k pos : Nat} {η : Head ζ .quot} {fl : FLevel} {rl : RawLevel ℓ}
      {fα fr fβ ff fa : KExpr} {α' r' β' f' a' : Expr ζ ℓ k} :
      ζ.lookup pos = some ⟨.quot, η⟩ →
      FLevel.Denotes fl rl →
      KExpr.Denotes E ℓ k fα α' →
      KExpr.Denotes E ℓ k fr r' →
      KExpr.Denotes E ℓ k fβ β' →
      KExpr.Denotes E ℓ k ff f' →
      KExpr.Denotes E ℓ k fa a' →
      KExpr.Denotes E ℓ k (.quotInd pos fl fα fr fβ ff fa)
        (.quotInd η ⟦rl⟧ α' r' β' f' a')
  | natLit {k natPos num : Nat} {ηNat : Head ζ (.inductive Nat.sig)} :
      ζ.lookup natPos = some ⟨.inductive Nat.sig, ηNat⟩ →
      KExpr.Denotes E ℓ k (.natLit natPos num) (Expr.natLit ηNat num)
  | strLit {k : Nat} {sp : KStrPos} {str : String}
      {ηNat : Head ζ (.inductive Nat.sig)}
      {ηList : Head ζ (.inductive List.sig)}
      {ηChar : Head ζ (.inductive Char.sig)}
      {ηOfNat ηOfList : Head ζ (.const .def 0)} :
      ζ.lookup sp.natPos = some ⟨.inductive Nat.sig, ηNat⟩ →
      ζ.lookup sp.listPos = some ⟨.inductive List.sig, ηList⟩ →
      ζ.lookup sp.charPos = some ⟨.inductive Char.sig, ηChar⟩ →
      ζ.lookup sp.charOfNatPos = some ⟨.const .def 0, ηOfNat⟩ →
      ζ.lookup sp.stringOfListPos = some ⟨.const .def 0, ηOfList⟩ →
      KExpr.Denotes E ℓ k (.strLit sp str) (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str)
  | proj {k punitPos pos s : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
      {ηU : Head ζ (.inductive PUnit.sig)}
      (hs : s < ι.nsorts) {c : Fin (ι.nctors ⟨s, hs⟩)}
      (hi : IsEmpty (Fin (ι.nindices ⟨s, hs⟩)))
      {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
      {ps' : Fin ι.nparams → Expr ζ ℓ k}
      {fieldIdxNat : Sum Nat Nat}
      {fieldIdx : Fin (ι.ctors ⟨s, hs⟩ c).nfields ⊕ Fin (ι.ctors ⟨s, hs⟩ c).nrecFields}
      {fe : KExpr} {e' : Expr ζ ℓ k} :
      ζ.lookup punitPos = some ⟨.inductive PUnit.sig, ηU⟩ →
      ζ.lookup pos = some ⟨.inductive ι, η⟩ →
      fieldIdxNat = Sum.map Fin.val Fin.val fieldIdx →
      GenericProjOK E η ηU ⟨s, hs⟩ c hi ls v fieldIdx →
      KExpr.Denotes E ℓ k fe e' →
      KExpr.Denotes E ℓ k (.proj punitPos pos s fieldIdxNat fe)
        (canonicalProjTerm E η ηU ⟨s, hs⟩ c hi ls v ps' fieldIdx e')
  | app {k : Nat} {ff fa : KExpr} {f' a' : Expr ζ ℓ k} :
      KExpr.Denotes E ℓ k ff f' →
      KExpr.Denotes E ℓ k fa a' →
      KExpr.Denotes E ℓ k (.app ff fa) (.app f' a')
  | lam {k : Nat} {ft fb : KExpr} {t' : Expr ζ ℓ k} {b' : Expr ζ ℓ (k + 1)} :
      KExpr.Denotes E ℓ k ft t' →
      KExpr.Denotes E ℓ (k + 1) fb b' →
      KExpr.Denotes E ℓ k (.lam ft fb) (.lam t' b')
  | forallE {k : Nat} {ft fb : KExpr} {t' : Expr ζ ℓ k} {b' : Expr ζ ℓ (k + 1)} :
      KExpr.Denotes E ℓ k ft t' →
      KExpr.Denotes E ℓ (k + 1) fb b' →
      KExpr.Denotes E ℓ k (.forallE ft fb) (.forallE t' b')
  | letE {k : Nat} {ft fv fb : KExpr} {t' v' : Expr ζ ℓ k} {b' : Expr ζ ℓ (k + 1)} :
      KExpr.Denotes E ℓ k ft t' →
      KExpr.Denotes E ℓ k fv v' →
      KExpr.Denotes E ℓ (k + 1) fb b' →
      KExpr.Denotes E ℓ k (.letE ft fv fb) (.letE t' v' b')

private theorem array_attach_all_get {α : Type _} (xs : Array α) (p : α → Bool)
    (h : xs.attach.all (fun ⟨x, _⟩ => p x) = true) (i : Nat) (hi : i < xs.size) :
    p (xs[i]'hi) = true := by
  have hall := Array.all_eq_true.mp h i (by simp [hi])
  simpa using hall

/-- Uniqueness of `KExpr.Denotes` for any expression containing no generalized `.proj`. -/
theorem KExpr.Denotes.unique_of_noProj {ζ : Sigs} {E : Env ζ} {ℓ k : Nat} {e : KExpr}
    {e₁ e₂ : Expr ζ ℓ k}
    (hnp : e.noProj = true)
    (h₁ : KExpr.Denotes E ℓ k e e₁) (h₂ : KExpr.Denotes E ℓ k e e₂) :
    e₁ = e₂ := by
  induction h₁ with
  | bvar => cases h₂; rfl
  | sort hl₁ =>
    cases h₂ with | sort hl₂ => rw [hl₁.unique hl₂]
  | const hlu₁ hsz₁ hls₁ =>
    cases h₂ with | const hlu₂ hsz₂ hls₂ =>
      have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
      cases hpair
      congr 1
      funext j
      rw [(hls₁ j).unique (hls₂ j)]
  | head hd₁ =>
    cases h₂ with | head hd₂ => rw [hd₁.unique hd₂]
  | ind hs₁ hlu₁ hls₁ hdls₁ hps₁ hdps₁ his₁ hdis₁ ihps ihis =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    cases h₂ with | ind hs₂ hlu₂ hls₂ hdls₂ hps₂ hdps₂ his₂ hdis₂ =>
      have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
      cases hpair
      congr 1
      · funext j; rw [(hdls₁ j).unique (hdls₂ j)]
      · funext p; exact ihps p (array_attach_all_get _ _ hnp.1 _ _) (hdps₂ p)
      · funext i; exact ihis i (array_attach_all_get _ _ hnp.2 _ _) (hdis₂ i)
  | ctor hs₁ hc₁ hlu₁ hls₁ hdls₁ hps₁ hdps₁ hfds₁ hdfds₁ hrec₁ hdrec₁ ihps ihfds ihrec =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    cases h₂ with | ctor hs₂ hc₂ hlu₂ hls₂ hdls₂ hps₂ hdps₂ hfds₂ hdfds₂ hrec₂ hdrec₂ =>
      have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
      cases hpair
      congr 1
      · funext j; rw [(hdls₁ j).unique (hdls₂ j)]
      · funext p; exact ihps p (array_attach_all_get _ _ hnp.1.1 _ _) (hdps₂ p)
      · funext f; exact ihfds f (array_attach_all_get _ _ hnp.1.2 _ _) (hdfds₂ f)
      · funext f; exact ihrec f (array_attach_all_get _ _ hnp.2 _ _) (hdrec₂ f)
  | recr hlu₁ hs₁ hls₁ hdls₁ hdl₁ hps₁ hdps₁ hms₁ hdms₁ hmins₁ hdmins₁ his₁ hdis₁ hdmaj₁
      ihps ihms ihmins ihis ihmaj =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    cases h₂ with
    | recr hlu₂ hs₂ hls₂ hdls₂ hdl₂ hps₂ hdps₂ hms₂ hdms₂ hmins₂ hdmins₂ his₂ hdis₂ hdmaj₂ =>
      have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
      cases hpair
      have hseq := IndSig.sortIdxToSum_inj (hs₁.symm.trans hs₂)
      subst hseq
      congr 1
      · funext j; rw [(hdls₁ j).unique (hdls₂ j)]
      · rw [hdl₁.unique hdl₂]
      · funext p; exact ihps p (array_attach_all_get _ _ hnp.1.1.1.1 _ _) (hdps₂ p)
      · funext t; exact ihms t (array_attach_all_get _ _ hnp.1.1.1.2 _ _) (hdms₂ t)
      · funext t c; exact ihmins t c (array_attach_all_get _ _ hnp.1.1.2 _ _) (hdmins₂ t c)
      · funext i; exact ihis i (array_attach_all_get _ _ hnp.1.2 _ _) (hdis₂ i)
      · exact ihmaj hnp.2 hdmaj₂
  | quot hlu₁ hl₁ _ _ ihα ihr =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    cases h₂ with | quot hlu₂ hl₂ hα₂ hr₂ =>
      have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
      cases hpair
      rw [hl₁.unique hl₂, ihα hnp.1 hα₂, ihr hnp.2 hr₂]
  | quotMk hlu₁ hl₁ _ _ _ ihα ihr iha =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    cases h₂ with | quotMk hlu₂ hl₂ hα₂ hr₂ ha₂ =>
      have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
      cases hpair
      rw [hl₁.unique hl₂, ihα hnp.1.1 hα₂, ihr hnp.1.2 hr₂, iha hnp.2 ha₂]
  | quotLift hlu₁ hl₁ hl₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    cases h₂ with | quotLift hlu₂ hl₁' hl₂' hα₂ hr₂ hβ₂ hf₂ hh₂ ha₂ =>
      have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
      cases hpair
      rw [hl₁.unique hl₁', hl₂.unique hl₂', ihα hnp.1.1.1.1.1 hα₂, ihr hnp.1.1.1.1.2 hr₂,
        ihβ hnp.1.1.1.2 hβ₂, ihf hnp.1.1.2 hf₂, ihh hnp.1.2 hh₂, iha hnp.2 ha₂]
  | quotInd hlu₁ hl₁ _ _ _ _ _ ihα ihr ihβ ihf iha =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    cases h₂ with | quotInd hlu₂ hl₂ hα₂ hr₂ hβ₂ hf₂ ha₂ =>
      have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
      cases hpair
      rw [hl₁.unique hl₂, ihα hnp.1.1.1.1 hα₂, ihr hnp.1.1.1.2 hr₂,
        ihβ hnp.1.1.2 hβ₂, ihf hnp.1.2 hf₂, iha hnp.2 ha₂]
  | natLit hlu₁ =>
    cases h₂ with | natLit hlu₂ =>
      cases Option.some.inj (hlu₁.symm.trans hlu₂); rfl
  | strLit hN₁ hL₁ hC₁ hON₁ hOL₁ =>
    cases h₂ with | strLit hN₂ hL₂ hC₂ hON₂ hOL₂ =>
      cases Option.some.inj (hN₁.symm.trans hN₂)
      cases Option.some.inj (hL₁.symm.trans hL₂)
      cases Option.some.inj (hC₁.symm.trans hC₂)
      cases Option.some.inj (hON₁.symm.trans hON₂)
      cases Option.some.inj (hOL₁.symm.trans hOL₂)
      rfl
  | proj => simp [KExpr.noProj] at hnp
  | app _ _ ihf iha =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    cases h₂ with | app hf₂ ha₂ => rw [ihf hnp.1 hf₂, iha hnp.2 ha₂]
  | lam _ _ iht ihb =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    cases h₂ with | lam ht₂ hb₂ => rw [iht hnp.1 ht₂, ihb hnp.2 hb₂]
  | forallE _ _ iht ihb =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    cases h₂ with | forallE ht₂ hb₂ => rw [iht hnp.1 ht₂, ihb hnp.2 hb₂]
  | letE _ _ _ iht ihv ihb =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnp
    cases h₂ with | letE ht₂ hv₂ hb₂ => rw [iht hnp.1.1 ht₂, ihv hnp.1.2 hv₂, ihb hnp.2 hb₂]

/-! ### Denotation of kernel telescopes, inductive blocks, and environments -/

/-- Denotation of a telescope `Array KExpr` into `Ctx ζ ℓ a b`. -/
structure KTele.Denotes {ζ : Sigs} (E : Env ζ) (ℓ a b : Nat)
    (kt : Array KExpr) (Δ : Ctx ζ ℓ a b) : Prop where
  size : kt.size = b - a
  entries : ∀ (j : Nat) (hj : j < b - a),
    KExpr.Denotes E ℓ (a + j) (kt[j]'(size.symm ▸ hj))
      (Δ.entry (Nat.le_add_right a j) (by have := Δ.le; omega))

structure KField.Denotes {ζ : Sigs} (E : Env ζ) {ι : IndSig} {nfields : Nat}
    (kf : KField) (fd : Field ζ ι nfields) : Prop where
  type : KExpr.Denotes E ι.nlevels (ι.nparams + nfields) kf.type fd.type
  level : ∃ rl : RawLevel ι.nlevels, FLevel.Denotes kf.level rl ∧ ⟦rl⟧ = fd.level

/-- Denotation of a recursive field once its owning inductive block is installed at `η`. -/
structure KRecField.Denotes {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {nfields arity : Nat} {target : ι.SortIdx}
    (krf : KRecField) (rf : RecField ζ ι nfields arity target) : Prop where
  targetEq : krf.target = IndSig.sortIdxToSum target
  tele : KTele.Denotes E ι.nlevels (ι.nparams + nfields) (ι.nparams + nfields + arity) krf.tele rf.tele
  indicesSize : krf.indices.size = ι.allNindices target
  indices : ∀ i : Fin (ι.allNindices target),
    KExpr.Denotes E ι.nlevels (ι.nparams + nfields + arity)
      (krf.indices[i.val]'(indicesSize.symm ▸ i.isLt))
      ((rf.indices i).instSelf η)

structure KCtor.Denotes {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {s : Fin ι.nsorts} {csig : CtorSig ι.nsorts ι.nnested}
    (kc : KCtor) (ctor : Ctor ζ ι s csig) : Prop where
  ordinarySize : kc.ordinary.size = csig.nfields
  ordinary : ∀ f : Fin csig.nfields,
    KField.Denotes E (kc.ordinary[f.val]'(ordinarySize.symm ▸ f.isLt)) (ctor.ordinary f)
  recursiveSize : kc.recursive.size = csig.nrecFields
  recursive : ∀ f : Fin csig.nrecFields,
    KRecField.Denotes E η (kc.recursive[f.val]'(recursiveSize.symm ▸ f.isLt)) (ctor.recursive f)
  targetSize : kc.targetIndices.size = ι.nindices s
  targetIndices : ∀ i : Fin (ι.nindices s),
    KExpr.Denotes E ι.nlevels (ι.nparams + csig.nfields)
      (kc.targetIndices[i.val]'(targetSize.symm ▸ i.isLt)) (ctor.targetIndices i)

structure KAuxCtor.Denotes {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {a : Fin ι.nnested} {asig : AuxCtorSig ι.nsorts ι.nnested}
    (kac : KAuxCtor) (ac : AuxCtor ζ ι a asig) : Prop where
  ctorNfieldsEq : kac.ctorNfields = asig.ctorNfields
  ctorNrecFieldsEq : kac.ctorNrecFields = asig.ctorNrecFields
  ihFieldPosSize : kac.ihFieldPos.size = asig.nIhs
  ihFieldPos : ∀ f : Fin asig.nIhs,
    kac.ihFieldPos[f.val]'(ihFieldPosSize.symm ▸ f.isLt) = (asig.ihFieldPos f).val
  ihTargetSize : kac.ihTarget.size = asig.nIhs
  ihTarget : ∀ f : Fin asig.nIhs,
    kac.ihTarget[f.val]'(ihTargetSize.symm ▸ f.isLt) = IndSig.sortIdxToSum (asig.ihTarget f)
  ihTeleSize : kac.ihTele.size = asig.nIhs
  ihTele : ∀ f : Fin asig.nIhs,
    KTele.Denotes E ι.nlevels (ι.nparams + asig.ctorNfields + asig.ctorNrecFields)
      (ι.nparams + asig.ctorNfields + asig.ctorNrecFields + asig.ihArity f)
      (kac.ihTele[f.val]'(ihTeleSize.symm ▸ f.isLt))
      ((ac.ihTele f).instSelf η)
  ihIndicesSize : kac.ihIndices.size = asig.nIhs
  ihIndicesRow : ∀ f : Fin asig.nIhs,
    (kac.ihIndices[f.val]'(ihIndicesSize.symm ▸ f.isLt)).size = ι.allNindices (asig.ihTarget f)
  ihIndices : ∀ (f : Fin asig.nIhs) (i : Fin (ι.allNindices (asig.ihTarget f))),
    KExpr.Denotes E ι.nlevels
      (ι.nparams + asig.ctorNfields + asig.ctorNrecFields + asig.ihArity f)
      ((kac.ihIndices[f.val]'(ihIndicesSize.symm ▸ f.isLt))[i.val]'((ihIndicesRow f).symm ▸ i.isLt))
      ((ac.ihIndices f i).instSelf η)

structure KAuxSort.Denotes {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {a : Fin ι.nnested} (kaux : KAuxSort) (aux : AuxSort ζ ι a) : Prop where
  containerLookup : ζ.lookup kaux.containerPos = some ⟨.inductive aux.containerSig, aux.head⟩
  sortEq : kaux.sort = aux.sort.val
  nindicesEq : kaux.nindices = ι.auxNindices a
  levelsSize : kaux.levels.size = aux.containerSig.nlevels
  levels : ∀ k : Fin aux.containerSig.nlevels,
    ∃ rl : RawLevel ι.nlevels,
      FLevel.Denotes (kaux.levels[k.val]'(levelsSize.symm ▸ k.isLt)) rl ∧ ⟦rl⟧ = aux.levels k
  paramsSize : kaux.params.size = aux.containerSig.nparams
  params : ∀ q : Fin aux.containerSig.nparams,
    KExpr.Denotes E ι.nlevels ι.nparams
      (kaux.params[q.val]'(paramsSize.symm ▸ q.isLt))
      ((aux.params q).instSelf η)
  ctorsSize : kaux.ctors.size = ι.auxNctors a
  ctors : ∀ c : Fin (ι.auxNctors a),
    KAuxCtor.Denotes E η (kaux.ctors[c.val]'(ctorsSize.symm ▸ c.isLt)) (aux.ctors c)

structure KInductive.Denotes {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    (kI : KInductive) (I : Inductive ζ ι) : Prop where
  nlevelsEq : kI.nlevels = ι.nlevels
  params : KTele.Denotes E ι.nlevels 0 ι.nparams kI.params I.params
  indicesSize : kI.indices.size = ι.nsorts
  indices : ∀ s : Fin ι.nsorts,
    KTele.Denotes E ι.nlevels ι.nparams (ι.nparams + ι.nindices s)
      (kI.indices[s.val]'(indicesSize.symm ▸ s.isLt)) (I.indices s)
  level : ∃ rl : RawLevel ι.nlevels, FLevel.Denotes kI.level rl ∧ ⟦rl⟧ = I.level
  ctorsSize : kI.ctors.size = ι.nsorts
  ctorsRow : ∀ s : Fin ι.nsorts,
    (kI.ctors[s.val]'(ctorsSize.symm ▸ s.isLt)).size = ι.nctors s
  ctors : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
    KCtor.Denotes E η
      ((kI.ctors[s.val]'(ctorsSize.symm ▸ s.isLt))[c.val]'((ctorsRow s).symm ▸ c.isLt))
      (I.ctors s c)
  auxSize : kI.auxSorts.size = ι.nnested
  auxSorts : ∀ a : Fin ι.nnested,
    KAuxSort.Denotes E η (kI.auxSorts[a.val]'(auxSize.symm ▸ a.isLt)) (I.auxSorts a)

/-- Soundness of `KInductive.isStructure`. -/
theorem KInductive.isStructure_sound {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    (hden : KInductive.Denotes E η kI I) (his : kI.isStructure = true) :
    ∃ (hs : 0 < ι.nsorts) (hc : 0 < ι.nctors ⟨0, hs⟩),
      I.IsStructure ⟨0, hs⟩ ⟨0, hc⟩ := by
  unfold KInductive.isStructure at his
  split at his; swap; exact absurd his (by decide)
  split at his; swap; exact absurd his (by decide)
  split at his; swap; exact absurd his (by decide)
  split at his; swap; exact absurd his (by decide)
  split at his; swap; exact absurd his (by decide)
  rename_i h1 h2 h3 h4 h5
  simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero, Array.all_eq_true] at his
  have hns : ι.nsorts = 1 := by rw [← hden.ctorsSize, h1]
  have hs : 0 < ι.nsorts := by omega
  have hnc : ι.nctors ⟨0, hs⟩ = 1 := by rw [← hden.ctorsRow ⟨0, hs⟩, h5]
  have hc : 0 < ι.nctors ⟨0, hs⟩ := by omega
  have hnn : ι.nnested = 0 := by rw [← hden.auxSize, h3]
  have hni : ι.nindices ⟨0, hs⟩ = 0 := by
    have := (hden.indices ⟨0, hs⟩).size
    change kI.indices[0].size = ι.nparams + ι.nindices ⟨0, hs⟩ - ι.nparams at this
    omega
  have hcden := hden.ctors ⟨0, hs⟩ ⟨0, hc⟩
  have hnr : (ι.ctors ⟨0, hs⟩ ⟨0, hc⟩).nrecFields = 0 := by
    rw [← hcden.recursiveSize]; exact his.1
  refine ⟨hs, hc, {
    sort_unique := fun s' => Fin.ext (by have := s'.isLt; omega)
    ctor_unique := fun c' => Fin.ext (by have := c'.isLt; omega)
    no_nested := hnn
    no_indices := ⟨fun i => absurd i.isLt (by omega)⟩
    no_recursive := ⟨fun r => absurd r.isLt (by omega)⟩
    projectable := fun f => by
      have hf := his.2 f.val (by rw [hcden.ordinarySize]; exact f.isLt)
      obtain ⟨rlf, hrlf, heqf⟩ := (hcden.ordinary f).level
      obtain ⟨rlI, hrlI, heqI⟩ := hden.level
      rw [← heqf, ← heqI]
      rw [hden.nlevelsEq] at hf
      exact kLevelLe_sound hf hrlf (FLevel.Denotes.imax hrlf hrlI)
  }⟩

/-- Soundness of `KInductive.isSubsingleton`. -/
theorem KInductive.isSubsingleton_sound {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    (hden : KInductive.Denotes E η kI I) (hsub : kI.isSubsingleton = true) :
    I.Subsingleton := by
  unfold KInductive.isSubsingleton at hsub
  simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero, Array.all_eq_true] at hsub
  obtain ⟨haux, hctors⟩ := hsub
  refine .intro (by rw [← hden.auxSize, haux]) (fun s c c' => ?_) (fun s c => ?_)
  · have hs := hctors s.val (by rw [hden.ctorsSize]; exact s.isLt)
    simp only [decide_eq_true_eq] at hs
    have hle : ι.nctors s ≤ 1 := by rw [← hden.ctorsRow s]; exact hs.1
    exact Fin.ext (by have := c.isLt; have := c'.isLt; omega)
  · have hs := hctors s.val (by rw [hden.ctorsSize]; exact s.isLt)
    have hc := hs.2 c.val (by rw [hden.ctorsRow s]; exact c.isLt)
    simp only [Bool.or_eq_true, Array.isEmpty_iff_size_eq_zero,
      List.all_eq_true, List.mem_range] at hc
    have hcden := hden.ctors s c
    refine ⟨fun f => ?_, fun f => ?_⟩
    · have hf := hc.2 f.val (by rw [hcden.ordinarySize]; exact f.isLt)
      simp only [Array.any_eq_true] at hf
      rcases hf with hl | ⟨i, hi, hti⟩
      · left
        have hget : (kI.ctors[s.val]'(by rw [hden.ctorsSize]; exact s.isLt))[c.val]'(by
            rw [hden.ctorsRow s]; exact c.isLt) |>.ordinary[f.val]?.getD default =
          ((kI.ctors[s.val]'(by rw [hden.ctorsSize]; exact s.isLt))[c.val]'(by
            rw [hden.ctorsRow s]; exact c.isLt)).ordinary[f.val]'(by
            rw [hcden.ordinarySize]; exact f.isLt) := by
          simp [Array.getElem?_eq_getElem (show f.val < _ by rw [hcden.ordinarySize]; exact f.isLt)]
        rw [hget, hden.nlevelsEq] at hl
        obtain ⟨rl, hrl, heq⟩ := (hcden.ordinary f).level
        rw [← heq]
        exact kLevelEq_sound hl hrl .zero
      · right
        have hi' : i < ι.nindices s := by rw [← hcden.targetSize]; exact hi
        refine ⟨⟨i, hi'⟩, ?_⟩
        have hdenTi := hcden.targetIndices ⟨i, hi'⟩
        revert hti hdenTi
        generalize ((kI.ctors[s.val]'(by rw [hden.ctorsSize]; exact s.isLt))[c.val]'(by
          rw [hden.ctorsRow s]; exact c.isLt)).targetIndices[i] = ti
        generalize (I.ctors s c).targetIndices ⟨i, hi'⟩ = eTi
        cases ti with
        | bvar idx =>
          intro hti hdenTi
          simp only [beq_iff_eq] at hti
          cases hdenTi with | bvar hlt =>
            simp only [Expr.isVar, Option.some.injEq]
            have hsz := hcden.ordinarySize
            omega
        | _ => intro hti; simp at hti
    · rcases hc.1 with hempty | hzero
      · have hsz := hcden.recursiveSize
        have hlt := f.isLt
        omega
      · obtain ⟨rlI, hrlI, heqI⟩ := hden.level
        rw [hden.nlevelsEq] at hzero
        rw [← heqI]
        exact kLevelEq_sound hzero hrlI .zero

/-- Soundness of `KInductive.recAllowed`. -/
theorem KInductive.recAllowed_sound {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {kI : KInductive} {I : Inductive ζ ι}
    {ℓ : Nat} {fls : Array FLevel} {fl : FLevel}
    {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    (hden : KInductive.Denotes E η kI I)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl)
    (hal : kI.recAllowed ℓ fls fl = true) :
    I.RecAllowed (fun j => ⟦rls j⟧) ⟦rl⟧ := by
  unfold KInductive.recAllowed at hal
  split at hal
  · rename_i hz
    rw [kLevelEq_sound hz hdl .zero]
    exact Inductive.RecAllowed.zero _
  · split at hal
    · rename_i hle
      right
      obtain ⟨rlI, hrlI, heqI⟩ := hden.level
      have hinst : FLevel.Denotes (kI.level.inst fls) rlI{rls} :=
        hrlI.inst hls hdls
      have hle' := kLevelLe_sound hle hdl (.imax hdl hinst)
      rw [← heqI]
      have hmk : (⟦rlI{rls}⟧ : Level ℓ) = (⟦rlI⟧ : Level ι.nlevels){fun j => ⟦rls j⟧} :=
        Level.mk_inst rls rlI
      intro ν
      have h1 : Level.eval ν (⟦rl⟧ : Level ℓ) ≤
          Level.eval ν (Level.imax ⟦rl⟧ ⟦rlI{rls}⟧) := hle' ν
      rw [hmk] at h1
      exact h1
    · left
      exact KInductive.isSubsingleton_sound hden hal

/-- Denotation of a single entry at position `pos` in an environment `E`. -/
inductive KEntry.Denotes {ζ : Sigs} (E : Env ζ) (pos : Nat) : KEntry → Prop where
  | axiom {nlevels : Nat} {ft : KExpr} {η : Head ζ (.const .axiom nlevels)} :
      ζ.lookup pos = some ⟨.const .axiom nlevels, η⟩ →
      KExpr.Denotes E nlevels 0 ft (E.get η).constType →
      KEntry.Denotes E pos (.axiom nlevels ft)
  | theorem {nlevels : Nat} {ft : KExpr} {η : Head ζ (.const .opaque nlevels)} :
      ζ.lookup pos = some ⟨.const .opaque nlevels, η⟩ →
      KExpr.Denotes E nlevels 0 ft (E.get η).constType →
      (E[.nil] ⊢ (E.get η).constType : .sort .zero) →
      KEntry.Denotes E pos (.theorem nlevels ft)
  | opaque {nlevels : Nat} {ft : KExpr} {η : Head ζ (.const .opaque nlevels)} :
      ζ.lookup pos = some ⟨.const .opaque nlevels, η⟩ →
      KExpr.Denotes E nlevels 0 ft (E.get η).constType →
      KEntry.Denotes E pos (.opaque nlevels ft)
  | def {nlevels : Nat} {ft fv : KExpr} {height : Nat} {η : Head ζ (.const .def nlevels)} :
      ζ.lookup pos = some ⟨.const .def nlevels, η⟩ →
      KExpr.Denotes E nlevels 0 ft (E.get η).constType →
      KExpr.Denotes E nlevels 0 fv (E.get η).defValue →
      KEntry.Denotes E pos (.def nlevels ft fv height)
  | inductive {ι : IndSig} {kI : KInductive} {η : Head ζ (.inductive ι)} :
      ζ.lookup pos = some ⟨.inductive ι, η⟩ →
      KInductive.Denotes E η kI (E.get η).block →
      KEntry.Denotes E pos (.inductive kI)
  | quot {eqPos : Nat} {η : Head ζ .quot} :
      ζ.lookup pos = some ⟨.quot, η⟩ →
      ζ.lookup eqPos = some ⟨.inductive Eq.sig, (E.get η).eqHead⟩ →
      KEntry.Denotes E pos (.quot eqPos)

/-- Denotation of a full kernel environment `KEnv` into `E : Env ζ`. -/
structure KEnv.Denotes {ζ : Sigs} (kE : KEnv) (E : Env ζ) : Prop where
  size : kE.size = ζ.length
  entries : ∀ (pos : Nat) (h : pos < kE.size), KEntry.Denotes E pos kE[pos]

end Metalean.Checker.Value
