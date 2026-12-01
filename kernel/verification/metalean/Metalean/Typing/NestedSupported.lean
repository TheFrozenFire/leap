/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Defs

/-!
# Syntactic certificate for nested-inductive consistency (`Inductive.NestedSupported`)

Pure calculus definitions (independent of the set-theoretic model and fixed-point machinery):
- Variable avoidance (`Expr.avoidsVar`) and uniform self-occurrences (`Expr.SelfUniform`),
- Container states (`NestedState`) and positive-presentation certificates
  (`NestedPosField`, `NestedCtorValid`, `NestedStateValid`, `Inductive.NestedSupported`).

This module is imported by both the executable checker bridge (`Checker/Value/NestedSound.lean`)
and the set-theoretic model (`SetSemantics/Consistency/NestedInductive.lean`).
-/

@[expose] public section

namespace Metalean

open CategoryTheory

/-! ## Variable avoidance (`Expr.avoidsVar`) -/

/-- Lift a variable mask under one binder (the new innermost variable is NOT avoided). -/
@[reducible] def liftVarMask {n : Nat} (p : Var n → Bool) : Var (n + 1) → Bool :=
  Fin.lastCases false p

/-- `e.avoidsVar p = true` iff no free variable `v` occurring in `e` has `p v = true`. -/
def Expr.avoidsVar {ζ : Sigs} {ℓ : Nat} : {n : Nat} → (Var n → Bool) → Expr ζ ℓ n → Bool
  | _, p, .var v => !(p v)
  | _, _, .sort _ => true
  | _, _, .const _ _ => true
  | _, p, .ind _ _ _ ps is =>
      (List.finRange _).all (fun i => (ps i).avoidsVar p) &&
      (List.finRange _).all (fun i => (is i).avoidsVar p)
  | _, p, .ctor _ _ _ _ ps fds recFds =>
      (List.finRange _).all (fun i => (ps i).avoidsVar p) &&
      (List.finRange _).all (fun i => (fds i).avoidsVar p) &&
      (List.finRange _).all (fun i => (recFds i).avoidsVar p)
  | _, p, .recr _ _ _ _ ps ms mins is maj =>
      (List.finRange _).all (fun i => (ps i).avoidsVar p) &&
      (List.finRange _).all (fun s => (ms (.inl s)).avoidsVar p) &&
      (List.finRange _).all (fun a => (ms (.inr a)).avoidsVar p) &&
      (List.finRange _).all (fun s => (List.finRange _).all (fun c => (mins (.inl s) c).avoidsVar p)) &&
      (List.finRange _).all (fun a => (List.finRange _).all (fun c => (mins (.inr a) c).avoidsVar p)) &&
      (List.finRange _).all (fun i => (is i).avoidsVar p) &&
      maj.avoidsVar p
  | _, p, .quot _ _ α r => α.avoidsVar p && r.avoidsVar p
  | _, p, .quotMk _ _ α r a => α.avoidsVar p && r.avoidsVar p && a.avoidsVar p
  | _, p, .quotLift _ _ _ α r β f h a =>
      α.avoidsVar p && r.avoidsVar p && β.avoidsVar p &&
      f.avoidsVar p && h.avoidsVar p && a.avoidsVar p
  | _, p, .quotInd _ _ α r β f a =>
      α.avoidsVar p && r.avoidsVar p && β.avoidsVar p && f.avoidsVar p && a.avoidsVar p
  | _, p, .app f a => f.avoidsVar p && a.avoidsVar p
  | _, p, .lam t b => t.avoidsVar p && b.avoidsVar (liftVarMask p)
  | _, p, .forallE t b => t.avoidsVar p && b.avoidsVar (liftVarMask p)
  | _, p, .letE t v b => t.avoidsVar p && v.avoidsVar p && b.avoidsVar (liftVarMask p)

theorem Expr.avoidsVar_instL {ζ : Sigs} {ℓ ℓ' : Nat} (ls : Param ℓ → Level ℓ') :
    ∀ {n : Nat} {p : Var n → Bool} (e : Expr ζ ℓ n),
      (e{ls}).avoidsVar p = e.avoidsVar p
  | _, _, .var _ => rfl
  | _, _, .sort _ => rfl
  | _, _, .const _ _ => rfl
  | _, p, .ind _ _ _ ps is => by
      simp only [Expr.inst_ind, avoidsVar, InstLevel.inst_apply]
      congr 1
      · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (ps i))
      · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (is i))
  | _, p, .ctor _ _ _ _ ps fds recFds => by
      simp only [Expr.inst_ctor, avoidsVar, InstLevel.inst_apply]
      congr 1; congr 1
      · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (ps i))
      · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (fds i))
      · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (recFds i))
  | _, p, .recr _ _ _ _ ps ms mins is maj => by
      simp only [Expr.inst_recr, avoidsVar, InstLevel.inst_apply]
      congr 1
      · congr 1
        · congr 1
          · congr 1
            · congr 1
              · congr 1
                · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (ps i))
                · exact congrArg (List.finRange _).all (funext fun s => avoidsVar_instL ls (ms (.inl s)))
              · exact congrArg (List.finRange _).all (funext fun a => avoidsVar_instL ls (ms (.inr a)))
            · exact congrArg (List.finRange _).all (funext fun s =>
                congrArg (List.finRange _).all (funext fun c => avoidsVar_instL ls (mins (.inl s) c)))
          · exact congrArg (List.finRange _).all (funext fun a =>
              congrArg (List.finRange _).all (funext fun c => avoidsVar_instL ls (mins (.inr a) c)))
        · exact congrArg (List.finRange _).all (funext fun i => avoidsVar_instL ls (is i))
      · exact avoidsVar_instL ls maj
  | _, p, .quot _ _ α r => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .quotMk _ _ α r a => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .quotLift _ _ _ α r β f h a => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .quotInd _ _ α r β f a => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .app f a => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .lam t b => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .forallE t b => by simp [avoidsVar, avoidsVar_instL ls]
  | _, p, .letE t v b => by simp [avoidsVar, avoidsVar_instL ls]

/-! ## Uniform self-occurrences (`Expr.SelfUniform`) -/

/-- Every occurrence of `Head.here` in `e` is `.ind .here s Level.param (fun p => .var p) is`
with uniformly self-uniform `is` (no `.ctor .here` or `.recr .here`). -/
def Expr.SelfUniform {ζ₀ : Sigs} {ι : IndSig} :
    {n : Nat} → (hn : ι.nparams ≤ n) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n → Prop
  | _, _, .var _ => True
  | _, _, .sort _ => True
  | _, _, .const _ _ => True
  | _, hn, .ind η _ ls ps is =>
      (match η with
      | .here => ls = Level.param ∧ ∀ p : Fin ι.nparams, ps p = .var ⟨p.val, by omega⟩
      | .there _ => ∀ p, (ps p).SelfUniform hn) ∧
      (∀ i, (is i).SelfUniform hn)
  | _, hn, .ctor η _ _ _ ps fds recFds =>
      (match η with
      | .here => False
      | .there _ => True) ∧
      (∀ p, (ps p).SelfUniform hn) ∧
      (∀ f, (fds f).SelfUniform hn) ∧
      (∀ r, (recFds r).SelfUniform hn)
  | _, hn, .recr η _ _ _ ps ms mins is maj =>
      (match η with
      | .here => False
      | .there _ => True) ∧
      (∀ p, (ps p).SelfUniform hn) ∧
      (∀ t, (ms t).SelfUniform hn) ∧
      (∀ t c, (mins t c).SelfUniform hn) ∧
      (∀ i, (is i).SelfUniform hn) ∧
      maj.SelfUniform hn
  | _, hn, .quot _ _ α r => α.SelfUniform hn ∧ r.SelfUniform hn
  | _, hn, .quotMk _ _ α r a => α.SelfUniform hn ∧ r.SelfUniform hn ∧ a.SelfUniform hn
  | _, hn, .quotLift _ _ _ α r β f h a =>
      α.SelfUniform hn ∧ r.SelfUniform hn ∧ β.SelfUniform hn ∧
      f.SelfUniform hn ∧ h.SelfUniform hn ∧ a.SelfUniform hn
  | _, hn, .quotInd _ _ α r β f a =>
      α.SelfUniform hn ∧ r.SelfUniform hn ∧ β.SelfUniform hn ∧ f.SelfUniform hn ∧ a.SelfUniform hn
  | _, hn, .app f a => f.SelfUniform hn ∧ a.SelfUniform hn
  | _, hn, .lam t b => t.SelfUniform hn ∧ b.SelfUniform (by omega)
  | _, hn, .forallE t b => t.SelfUniform hn ∧ b.SelfUniform (by omega)
  | _, hn, .letE t v b => t.SelfUniform hn ∧ v.SelfUniform hn ∧ b.SelfUniform (by omega)

/-! ## Calculus nested-inductive admission (`Inductive.NestedSupported`) -/

section NestedSupportedDefs

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}

/-- A container state in the closed positive presentation graph of a nested inductive block `I`. -/
structure NestedState (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) where
  sig : IndSig
  head : Head ζ₀ (.inductive sig)
  sort : Fin sig.nsorts
  levels : Fin sig.nlevels → Level ι.nlevels
  params : Fin sig.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams

/-- Container state corresponding to auxiliary sort `a` of `I`. -/
def NestedState.ofAux (I : Inductive ζ₀ ι) (a : Fin ι.nnested) : NestedState E₀ I where
  sig := (I.auxSorts a).containerSig
  head := (I.auxSorts a).head
  sort := (I.auxSorts a).sort
  levels := (I.auxSorts a).levels
  params := (I.auxSorts a).params

/-- Substitute `st`'s levels and parameters (lifted over `k` local variables) into an expression
from `E₀` in scope `st.sig.nparams + k`. -/
def NestedState.substParams (st : NestedState E₀ I) {k : Nat}
    (e : Expr ζ₀ st.sig.nlevels (st.sig.nparams + k)) :
    Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + k) :=
  (e.map (.step .refl)){st.levels}.subst (Subst.liftN st.params k)

/-- Substitute `st`'s levels and parameters lifted over `k₁` then `k₂` local variables. -/
def NestedState.substParams₂ (st : NestedState E₀ I) {k₁ k₂ : Nat}
    (e : Expr ζ₀ st.sig.nlevels (st.sig.nparams + k₁ + k₂)) :
    Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + k₁ + k₂) :=
  (e.map (.step .refl)){st.levels}.subst (Subst.liftN (Subst.liftN st.params k₁) k₂)

/-- Substitute `st`'s levels and parameters lifted over `k₁`, `k₂`, then `k₃` local variables. -/
def NestedState.substParams₃ (st : NestedState E₀ I) {k₁ k₂ k₃ : Nat}
    (e : Expr ζ₀ st.sig.nlevels (st.sig.nparams + k₁ + k₂ + k₃)) :
    Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + k₁ + k₂ + k₃) :=
  (e.map (.step .refl)){st.levels}.subst
    (Subst.liftN (Subst.liftN (Subst.liftN st.params k₁) k₂) k₃)

/-- Substitute `st`'s levels and parameters (lifted over `k₁` local variables) into a telescope
of length `k₂` from `E₀`. -/
def NestedState.substTele₂ (st : NestedState E₀ I) {k₁ k₂ : Nat}
    (Δ : Ctx ζ₀ st.sig.nlevels (st.sig.nparams + k₁) (st.sig.nparams + k₁ + k₂)) :
    Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + k₁) (ι.nparams + k₁ + k₂) :=
  Ctx.substN (Subst.liftN st.params k₁) k₂ ((Δ.map (.step .refl)){st.levels})

/-- Substitute `st`'s levels and parameters (lifted over `k₁` then `k₂` local variables) into a
telescope of length `k₃` from `E₀`. -/
def NestedState.substTele₃ (st : NestedState E₀ I) {k₁ k₂ k₃ : Nat}
    (Δ : Ctx ζ₀ st.sig.nlevels (st.sig.nparams + k₁ + k₂) (st.sig.nparams + k₁ + k₂ + k₃)) :
    Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + k₁ + k₂) (ι.nparams + k₁ + k₂ + k₃) :=
  Ctx.substN (Subst.liftN (Subst.liftN st.params k₁) k₂) k₃ ((Δ.map (.step .refl)){st.levels})

/-- The family of container states induced by a state `st` across all its primary and auxiliary
sorts `t : st.sig.SortIdx`. -/
def NestedState.fam (st : NestedState E₀ I) (t : st.sig.SortIdx) : NestedState E₀ I :=
  match t with
  | .inl s₁ => ⟨st.sig, st.head, s₁, st.levels, st.params⟩
  | .inr a₁ =>
      let I_st := (E₀.get st.head).block
      let aux₁ := I_st.auxSorts a₁
      ⟨aux₁.containerSig, aux₁.head, aux₁.sort, I_st.auxLevels a₁ st.levels,
        fun q => (((aux₁.params q).instSelf st.head).map (.step .refl)){st.levels}.subst st.params⟩

theorem NestedState.fam_nindices (st : NestedState E₀ I) (t : st.sig.SortIdx) :
    (st.fam t).sig.nindices (st.fam t).sort = st.sig.allNindices t := by
  cases t with
  | inl s₁ => rfl
  | inr a₁ => exact ((E₀.get st.head).block.auxSorts a₁).nindices_eq

/-- Full field context (outer params + instantiated auxiliary constructor ordinary & recursive
fields) for auxiliary sort `a₁` and constructor `c₁` of state `st₀`, in `E₀.snoc (.inductive I)`. -/
def NestedState.auxFieldCtx (st₀ : NestedState E₀ I) (a₁ : Fin st₀.sig.nnested)
    (c₁ : Fin (st₀.sig.auxNctors a₁)) :
    Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0
      (ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields) :=
  I.params.map (.step (sig := .inductive ι) .refl) ++
    Ctx.substN₂ st₀.params (st₀.sig.auxCtors a₁ c₁).ctorNfields (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
      (((E₀.allFieldTele st₀.head Level.param .var (.inr a₁) c₁).map (.step .refl)){st₀.levels})

/-- Ordinary-field context of constructor `c` of state `st` at prefix length `k`,
in `E₀.snoc (.inductive I)`. -/
def NestedState.ctorOrdCtx (st : NestedState E₀ I) (c : Fin (st.sig.nctors st.sort))
    (k : Nat) (hk : k ≤ (st.sig.ctors st.sort c).nfields) :
    Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 (ι.nparams + k) :=
  let I_st := (E₀.get st.head).block
  I.params.map (.step (sig := .inductive ι) .refl) ++
    Ctx.substN st.params k ((((I_st.ctors st.sort c).ordinaryTeleAux k hk).map (.step .refl)){st.levels})

/-- Variable-avoidance mask over `ι.nparams + k + extra` that forbids every earlier ordinary field
marked as a child by `isChild`. -/
def childAvoidMask {nOrd : Nat} (isChild : Fin nOrd → Bool)
    (k extra : Nat) (hk : k ≤ nOrd) : Fin (ι.nparams + k + extra) → Bool :=
  fun v =>
    if h1 : ι.nparams ≤ v.val then
      if h2 : v.val < ι.nparams + k then
        isChild ⟨v.val - ι.nparams, by omega⟩
      else false
    else false

/-- Every binder in telescope `Δ` avoids all child fields before `k`. -/
def TeleAvoidsChild {nOrd : Nat} (isChild : Fin nOrd → Bool)
    (k : Nat) (hk : k ≤ nOrd) {arity : Nat}
    (Δ : Ctx ζ₀ ι.nlevels (ι.nparams + k) (ι.nparams + k + arity)) : Prop :=
  ∀ j : Fin arity, (Δ.proj j).avoidsVar (childAvoidMask (ι := ι) isChild k j.val hk)

/-- Number of indices of a positive child target (either primary sort of `I` or state in `S`). -/
def NestedTarget.nindices {nStates : Nat} (S : Fin nStates → NestedState E₀ I) :
    Sum (Fin ι.nsorts) (Fin nStates) → Nat
  | .inl s' => ι.nindices s'
  | .inr k' => (S k').sig.nindices (S k').sort

/-- Whether a positive child target can have constructors (is live). -/
def NestedTarget.isLive {nStates : Nat} (S : Fin nStates → NestedState E₀ I) :
    Sum (Fin ι.nsorts) (Fin nStates) → Prop
  | .inl _ => True
  | .inr k' => 0 < (S k').sig.nctors (S k').sort

/-- Syntactic target sort expression of a positive child field in `E₀.snoc (.inductive I)`. -/
def NestedTarget.sortExpr {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (k arity : Nat) (tgt : Sum (Fin ι.nsorts) (Fin nStates))
    (is₀ : Fin (NestedTarget.nindices S tgt) → Expr ζ₀ ι.nlevels (ι.nparams + k + arity)) :
    Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + k + arity) :=
  match tgt with
  | .inl s' =>
      .ind .here s' Level.param (fun p => .var ⟨p.val, by omega⟩) (fun i => (is₀ i).map (.step .refl))
  | .inr k' =>
      .ind (.there (S k').head) (S k').sort (S k').levels
        (fun q => ((S k').params q).wkN k |>.wkN arity)
        (fun i => (is₀ i).map (.step .refl))

/-- Positive child ordinary field specification for field `f` of constructor `(st, c)`. -/
structure NestedPosField {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st : NestedState E₀ I) (c : Fin (st.sig.nctors st.sort))
    (isChild : Fin (st.sig.ctors st.sort c).nfields → Bool)
    (f : Fin (st.sig.ctors st.sort c).nfields) where
  arity : Nat
  tele : Ctx ζ₀ ι.nlevels (ι.nparams + f.val) (ι.nparams + f.val + arity)
  teleAvoids : TeleAvoidsChild (ι := ι) isChild f.val (Nat.le_of_lt f.isLt) tele
  target : Sum (Fin ι.nsorts) (Fin nStates)
  indices : Fin (NestedTarget.nindices S target) → Expr ζ₀ ι.nlevels (ι.nparams + f.val + arity)
  conv : TypeEqNoRec E₀ I (st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))
    (st.substParams (((E₀.get st.head).block.ctors st.sort c).ordinary f).type)
    (Ctx.pi (NestedTarget.sortExpr S f.val arity target indices)
      (tele.map (.step .refl)))
  teleSmall : NestedTarget.isLive S target →
    TeleWFNoRec E₀ I I.LevelOK (st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))
      (tele.map (.step .refl))

/-- Target state matching a recursive field `r` of container constructor `(st, c)`. -/
def NestedRecTargetMatches {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st : NestedState E₀ I) (c : Fin (st.sig.nctors st.sort))
    (r : Fin (st.sig.ctors st.sort c).nrecFields) (k' : Fin nStates) : Prop :=
  let I_st := (E₀.get st.head).block
  match (st.sig.ctors st.sort c).recursiveTarget r with
  | .inl s₁ => S k' = ⟨st.sig, st.head, s₁, st.levels, st.params⟩
  | .inr a₁ =>
      let aux₁ := I_st.auxSorts a₁
      S k' = ⟨aux₁.containerSig, aux₁.head, aux₁.sort, I_st.auxLevels a₁ st.levels,
        fun q => (((aux₁.params q).instSelf st.head).map (.step .refl)){st.levels}.subst st.params⟩

/-- Positive-presentation certificate for one constructor `c` of container state `st`. -/
structure NestedCtorValid {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st : NestedState E₀ I) (c : Fin (st.sig.nctors st.sort)) where
  isChild : Fin (st.sig.ctors st.sort c).nfields → Bool
  ordNonChild : ∀ (f : Fin (st.sig.ctors st.sort c).nfields), isChild f = false →
    ∃ ty₀ : Expr ζ₀ ι.nlevels (ι.nparams + f.val),
      TypeEqNoRec E₀ I (st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))
        (st.substParams (((E₀.get st.head).block.ctors st.sort c).ordinary f).type)
        (ty₀.map (.step .refl)) ∧
      ty₀.avoidsVar (childAvoidMask (ι := ι) isChild f.val 0 (Nat.le_of_lt f.isLt))
  ordChild : ∀ (f : Fin (st.sig.ctors st.sort c).nfields), isChild f = true →
    NestedPosField (E₀ := E₀) (I := I) S st c isChild f
  targetNoHere : ∀ i : Fin (st.sig.nindices st.sort),
    ∃ ti₀ : Expr ζ₀ ι.nlevels (ι.nparams + (st.sig.ctors st.sort c).nfields),
      st.substParams (((E₀.get st.head).block.ctors st.sort c).targetIndices i) = ti₀.map (.step .refl)
  recTeleNoHere : ∀ (r : Fin (st.sig.ctors st.sort c).nrecFields)
      (j : Fin ((st.sig.ctors st.sort c).recursiveArity r)),
    ∃ b₀ : Expr ζ₀ ι.nlevels (ι.nparams + (st.sig.ctors st.sort c).nfields + j.val),
      st.substParams₂ ((((E₀.get st.head).block.ctors st.sort c).recursive r).tele.proj j) =
        b₀.map (.step .refl) ∧
      b₀.avoidsVar (childAvoidMask (ι := ι) isChild (st.sig.ctors st.sort c).nfields j.val le_rfl)
  recIdxNoHere : ∀ (r : Fin (st.sig.ctors st.sort c).nrecFields)
      (i : Fin (st.sig.allNindices ((st.sig.ctors st.sort c).recursiveTarget r))),
    ∃ r₀ : Expr ζ₀ ι.nlevels
        (ι.nparams + (st.sig.ctors st.sort c).nfields + (st.sig.ctors st.sort c).recursiveArity r),
      st.substParams₂ (((((E₀.get st.head).block.ctors st.sort c).recursive r).indices i).instSelf st.head) =
        r₀.map (.step .refl)
  recTarget : ∀ r : Fin (st.sig.ctors st.sort c).nrecFields,
    ∃ k' : Fin nStates, NestedRecTargetMatches S st c r k'

/-- Positive-presentation certificate for one container state `st` in `S`. -/
structure NestedStateValid {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st : NestedState E₀ I) where
  paramsTyping : ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl))
    (st.params q) (st.params q)
    (((E₀.snoc (.inductive I)).get (.there st.head)).block.paramType st.levels st.params q)
  levelPos : 0 < st.sig.nctors st.sort →
    Level.succ .zero ≤ (E₀.get st.head).block.level{st.levels}
  levelLe : 0 < st.sig.nctors st.sort →
    (E₀.get st.head).block.level{st.levels} ≤ I.level
  ctors : ∀ c : Fin (st.sig.nctors st.sort), NestedCtorValid (E₀ := E₀) (I := I) S st c

/-- Calculus-level admission certificate for a genuinely nested inductive block `I` over `E₀`,
sufficient (together with `InductiveBlockWF E₀ I` and `ι.nnested ≠ 0`) to construct a
set-theoretic model via `Env.Model.addNestedInductive`.

Scope: requires `1 ≤ I.level` under every level valuation (`levelPos`), bounded ordinary fields
and primary recursive binder telescopes (`ordSmall`, `recSmall`), predecessor-scoped primary
recursive indices (`recIdxNoHere`), `SelfUniform` parameters on advertised auxiliary views
targeted by a primary recursive field (`primAuxParamsUniform`), and a finite closed positive
presentation graph covering every advertised auxiliary view with `1 ≤ L_st ≤ I.level` on
nonempty states. Nothing is claimed for nested blocks that can live at level zero (such as
`Prop` or `Sort u`). -/
structure Inductive.NestedSupported (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) : Prop where
  levelPos : Level.succ .zero ≤ I.level
  ordSmall : ∀ s c f, I.LevelOK ((I.ctors s c).ordinary f).level
  recSmall : ∀ s c r,
    TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive r).tele
  recIdxNoHere : ∀ s c r i,
    ∃ e₀ : Expr ζ₀ ι.nlevels
        (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)
  primAuxParamsUniform : ∀ s c r (a : Fin ι.nnested),
    (ι.ctors s c).recursiveTarget r = .inr a →
    ∀ q, ((I.auxSorts a).params q).SelfUniform le_rfl
  graph : ∃ (nStates : Nat) (S : Fin nStates → NestedState E₀ I)
      (auxIdx : Fin ι.nnested → Fin nStates)
      (_ : ∀ k, NestedStateValid (E₀ := E₀) (I := I) S (S k)),
      ∀ a, S (auxIdx a) = NestedState.ofAux I a

/-! ## Generalization to blocks that can live at level zero (`Inductive.NestedSupported₀`) -/

/-- Apply a renaming `ρ : Ren m n` across a telescope of length `k`, lifting `ρ` under each binder. -/
def Ctx.renameN {ζ : Sigs} {ℓ m n : Nat} (ρ : Ren m n) :
    {k : Nat} → Ctx ζ ℓ m (m + k) → Ctx ζ ℓ n (n + k)
  | 0, _ => .nil
  | k + 1, .snoc Δ t => .snoc (Ctx.renameN ρ Δ) (t.rename (ρ.liftN k))

/-- Renaming that fixes the first `base` variables, shifts the `d₁` variables above `base` to
start at `nF`, and adapts the binder count along `hd : d₁ = d₂`. -/
def wkInsertCastRen {base nF d₁ d₂ : Nat} (h : base ≤ nF) (hd : d₁ = d₂) :
    Ren (base + d₁) (nF + d₂) :=
  fun v => Fin.cast (by omega) (Ren.liftN (Fin.castLE h) d₁ v)

/-- Binder-by-binder `TypeEqNoRec` agreement between two telescopes `Δ₁` and `Δ₂`
over base context `Γ`. -/
def TeleEqNoRec (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {ℓ n m : Nat}
    (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n)
    (Δ₁ Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m) : Prop :=
  Tele.Forall₂ (fun Δ₁' _ A B => TypeEqNoRec E₀ I (Γ ++ Δ₁') A B) Δ₁ Δ₂

/-- Index-by-index `DefeqNoRec` agreement (and typing when `is₁ = is₂`) between two index tuples
`is₁, is₂` against an index telescope `Δ_idx` instantiated at `ls_t` and `ps_t`. -/
def TeleIdxEqNoRec (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {ℓ n ℓ₀ a m : Nat}
    (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n)
    (Δ_idx : Ctx (ζ₀.snoc (.inductive ι)) ℓ₀ a (a + m))
    (ls_t : Fin ℓ₀ → Level ℓ)
    (ps_t : Fin a → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (is₁ is₂ : Fin m → Expr (ζ₀.snoc (.inductive ι)) ℓ n) : Prop :=
  ∀ i : Fin m,
    DefeqNoRec E₀ I Γ (is₁ i) (is₂ i)
      (((Δ_idx.proj i){ls_t}).subst (Fin.append ps_t fun prev => is₁ (prev.castLE i.isLt.le)))

/-- Index-by-index `DefeqNoRec` agreement (or typing when `is₁ = is₂`) for a `NestedTarget`
`tgt` (primary sort of `I` or state in `S`) in scope `n ≥ ι.nparams`. -/
def NestedTarget.IdxEqNoRec {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    {n : Nat} (hn : ι.nparams ≤ n)
    (Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 n)
    (tgt : Sum (Fin ι.nsorts) (Fin nStates))
    (is₁ is₂ : Fin (NestedTarget.nindices S tgt) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n) : Prop :=
  match tgt with
  | .inl s' =>
      TeleIdxEqNoRec E₀ I Γ ((I.indices s').map (.step .refl)) Level.param
        (fun p => .var ⟨p.val, by omega⟩) is₁ is₂
  | .inr k' =>
      let st' := S k'
      TeleIdxEqNoRec E₀ I Γ (((E₀.get st'.head).block.indices st'.sort).map (.step .refl))
        st'.levels (fun q => (st'.params q).rename (Fin.castLE hn)) is₁ is₂

/-- Positive-presentation certificate for one container state `st` in `S`, using the
pointwise-at-positive-valuations level pair `(M6)` and `I.LevelOK` on nonempty states
(vacuous when `I.level{ls} = 0`, and equivalent to `1 ≤ L_st{ls} ≤ I.level{ls}` when
`I.level{ls} ≥ 1`). -/
structure NestedStateValid₀ {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st : NestedState E₀ I) where
  paramsTyping : ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl))
    (st.params q) (st.params q)
    (((E₀.snoc (.inductive I)).get (.there st.head)).block.paramType st.levels st.params q)
  levelRel : 0 < st.sig.nctors st.sort →
    I.level ≤ Level.imax I.level ((E₀.get st.head).block.level{st.levels})
  levelOk : 0 < st.sig.nctors st.sort →
    I.LevelOK ((E₀.get st.head).block.level{st.levels})
  ctors : ∀ c : Fin (st.sig.nctors st.sort), NestedCtorValid (E₀ := E₀) (I := I) S st c

/-- Convert a positive-level `NestedStateValid` into `NestedStateValid₀`. -/
def NestedStateValid.toNestedStateValid₀ {nStates : Nat} {S : Fin nStates → NestedState E₀ I}
    {st : NestedState E₀ I} (h : NestedStateValid (E₀ := E₀) (I := I) S st) :
    NestedStateValid₀ (E₀ := E₀) (I := I) S st where
  paramsTyping := h.paramsTyping
  levelRel hne := by
    intro ν
    have hpos := h.levelPos hne ν
    rw [Level.eval_succ, Level.eval_zero] at hpos
    rw [Level.eval_imax]
    simp only [Nat.imax]
    split
    · omega
    · exact Nat.le_max_left _ _
  levelOk hne := by
    intro ν
    have hle := h.levelLe hne ν
    rw [Level.eval_imax]
    simp only [Nat.imax]
    split
    · omega
    · exact Nat.max_le.mpr ⟨hle, le_rfl⟩
  ctors := h.ctors

/-- An ordinary-child edge `(st₀.fam (.inr a₁), fd, k')` is backed by an `(M8)` IH slot `f`
of `st₀` at `(a₁, c₁)`, with matching field position, target state, arity, and
`TeleEqNoRec` / `NestedTarget.IdxEqNoRec` agreement between `pf` and `st₀`'s substituted
`ihTele f` / `ihIndices f`. -/
def NestedOrdEdgeBacked {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st₀ : NestedState E₀ I) (a₁ : Fin st₀.sig.nnested) (c₁ : Fin (st₀.sig.auxNctors a₁))
    {isChild : Fin ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
        (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nfields → Bool}
    {fd : Fin ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
        (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nfields}
    (pf : NestedPosField (E₀ := E₀) (I := I) S (st₀.fam (.inr a₁))
        (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm) isChild fd)
    (k' : Fin nStates) (htgt : pf.target = .inr k') : Prop :=
  let B := (E₀.get st₀.head).block
  let aux₁ := B.auxSorts a₁
  let ac₁ := aux₁.ctors c₁
  let nF := ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
  let Γ_F := st₀.auxFieldCtx a₁ c₁
  ∃ (f : Fin (st₀.sig.auxCtors a₁ c₁).nIhs),
    ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f).val = fd.val ∧
    S k' = st₀.fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f) ∧
    ∃ (harity : pf.arity = (st₀.sig.auxCtors a₁ c₁).ihArity f),
      let hbase : ι.nparams + fd.val ≤ nF := by
        have hlt := fd.isLt
        have heq := (aux₁.ctorArity_eq c₁).1
        dsimp only [NestedState.fam, aux₁, B, nF] at hlt heq ⊢
        omega
      let Δ_pf : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels nF (nF + (st₀.sig.auxCtors a₁ c₁).ihArity f) :=
        (Ctx.renameN (Fin.castLE hbase) (pf.tele.map (.step .refl))).castEnd (by omega)
      let Δ_ih : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels nF (nF + (st₀.sig.auxCtors a₁ c₁).ihArity f) :=
        st₀.substTele₃ ((ac₁.ihTele f).instSelf st₀.head)
      TeleEqNoRec E₀ I Γ_F Δ_pf Δ_ih ∧
      ∃ (hidxEq : (S k').sig.nindices (S k').sort =
          st₀.sig.allNindices ((st₀.sig.auxCtors a₁ c₁).ihTarget f)),
        NestedTarget.IdxEqNoRec S (by omega) (Γ_F ++ Δ_pf) (.inr k')
          (fun i => ((pf.indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))).map (.step .refl)).rename
            (wkInsertCastRen hbase harity))
          (fun i => st₀.substParams₃ ((ac₁.ihIndices f (i.cast hidxEq)).instSelf st₀.head))

/-- A native recursive-field edge `(st₀.fam (.inr a₁), r, k')` is backed by an `(M8)` IH slot `f`
of `st₀` at `(a₁, c₁)`, with matching field position, target state, arity, and
`TeleEqNoRec` / `NestedTarget.IdxEqNoRec` agreement between `r` (instantiated at `st₀.fam (.inr a₁)`)
and `st₀`'s substituted `ihTele f` / `ihIndices f`. -/
def NestedRecEdgeBacked {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st₀ : NestedState E₀ I) (a₁ : Fin st₀.sig.nnested) (c₁ : Fin (st₀.sig.auxNctors a₁))
    (r : Fin ((st₀.fam (.inr a₁)).sig.ctors (st₀.fam (.inr a₁)).sort
        (c₁.cast ((E₀.get st₀.head).block.auxSorts a₁).nctors_eq.symm)).nrecFields)
    (k' : Fin nStates) : Prop :=
  let B := (E₀.get st₀.head).block
  let aux₁ := B.auxSorts a₁
  let ac₁ := aux₁.ctors c₁
  let st := st₀.fam (.inr a₁)
  let c' := c₁.cast aux₁.nctors_eq.symm
  let nOrd := (st.sig.ctors st.sort c').nfields
  let nF := ι.nparams + (st₀.sig.auxCtors a₁ c₁).ctorNfields + (st₀.sig.auxCtors a₁ c₁).ctorNrecFields
  let Γ_F := st₀.auxFieldCtx a₁ c₁
  let rfd := (((E₀.get st.head).block.ctors st.sort c').recursive r)
  ∃ (f : Fin (st₀.sig.auxCtors a₁ c₁).nIhs),
    ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f).val = (st₀.sig.auxCtors a₁ c₁).ctorNfields + r.val ∧
    S k' = st₀.fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f) ∧
    ∃ (harity : (st.sig.ctors st.sort c').recursiveArity r = (st₀.sig.auxCtors a₁ c₁).ihArity f),
      let hbase : ι.nparams + nOrd ≤ nF := by
        have heq := (aux₁.ctorArity_eq c₁).1
        dsimp only [nOrd, st, c', aux₁, B, nF, NestedState.fam] at heq ⊢
        omega
      let Δ_r : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels nF (nF + (st₀.sig.auxCtors a₁ c₁).ihArity f) :=
        (Ctx.renameN (Fin.castLE hbase) (st.substTele₂ rfd.tele)).castEnd (by omega)
      let Δ_ih : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels nF (nF + (st₀.sig.auxCtors a₁ c₁).ihArity f) :=
        st₀.substTele₃ ((ac₁.ihTele f).instSelf st₀.head)
      TeleEqNoRec E₀ I Γ_F Δ_r Δ_ih ∧
      ∃ (hidxEqR : (S k').sig.nindices (S k').sort =
          st.sig.allNindices ((st.sig.ctors st.sort c').recursiveTarget r))
        (hidxEqI : (S k').sig.nindices (S k').sort =
          st₀.sig.allNindices ((st₀.sig.auxCtors a₁ c₁).ihTarget f)),
        NestedTarget.IdxEqNoRec S (by omega) (Γ_F ++ Δ_r) (.inr k')
          (fun i => (st.substParams₂ ((rfd.indices (i.cast hidxEqR)).instSelf st.head)).rename
            (wkInsertCastRen hbase harity))
          (fun i => st₀.substParams₃ ((ac₁.ihIndices f (i.cast hidxEqI)).instSelf st₀.head))

/-- `(M8)` IH slot `f` of advertised auxiliary constructor `(a, c)` of the new block `I`
corresponds to either an ordinary child field (`NestedPosField`) or a native recursive field
of `NestedState.ofAux I a`, with matching target, arity, and `TeleEqNoRec` / `NestedTarget.IdxEqNoRec`
agreement. -/
def NestedIhChild {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (auxIdx : Fin ι.nnested → Fin nStates)
    (hvalid : ∀ k, NestedStateValid₀ (E₀ := E₀) (I := I) S (S k))
    (haux : ∀ a, S (auxIdx a) = NestedState.ofAux I a)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) (f : Fin (ι.auxCtors a c).nIhs) : Prop :=
  let aux := I.auxSorts a
  let st := NestedState.ofAux (E₀ := E₀) I a
  let c' := c.cast aux.nctors_eq.symm
  let hv : NestedStateValid₀ (E₀ := E₀) (I := I) S (NestedState.ofAux (E₀ := E₀) I a) :=
    haux a ▸ hvalid (auxIdx a)
  let hc := hv.ctors c'
  let ac := aux.ctors c
  let nF := ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields
  let Γ_F : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 nF :=
    I.params.map (.step (sig := .inductive ι) .refl) ++
      (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c
  let pos := (ι.auxCtors a c).ihFieldPos f
  let tgt : Sum (Fin ι.nsorts) (Fin nStates) :=
    match (ι.auxCtors a c).ihTarget f with
    | .inl s' => .inl s'
    | .inr a' => .inr (auxIdx a')
  if hpos : pos.val < (ι.auxCtors a c).ctorNfields then
    let fd : Fin (st.sig.ctors st.sort c').nfields :=
      ⟨pos.val, by
        have heq := (aux.ctorArity_eq c).1
        dsimp only [st, c', aux, NestedState.ofAux] at heq ⊢
        omega⟩
    ∃ (his : hc.isChild fd = true),
      let pf := hc.ordChild fd his
      pf.target = tgt ∧
      ∃ (harity : pf.arity = (ι.auxCtors a c).ihArity f),
        let hbase : ι.nparams + fd.val ≤ nF := by dsimp only [fd, nF]; omega
        let Δ_pf : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels nF (nF + (ι.auxCtors a c).ihArity f) :=
          (Ctx.renameN (Fin.castLE hbase) (pf.tele.map (.step .refl))).castEnd (by omega)
        TeleEqNoRec E₀ I Γ_F Δ_pf (ac.ihTele f) ∧
        ∃ (hidxPf : NestedTarget.nindices S tgt = NestedTarget.nindices S pf.target)
          (hidxIh : NestedTarget.nindices S tgt = ι.allNindices ((ι.auxCtors a c).ihTarget f)),
          NestedTarget.IdxEqNoRec S (by omega) (Γ_F ++ Δ_pf) tgt
            (fun i => ((pf.indices (i.cast hidxPf)).map (.step .refl)).rename
              (wkInsertCastRen hbase harity))
            (fun i => ac.ihIndices f (i.cast hidxIh))
  else
    let r : Fin (st.sig.ctors st.sort c').nrecFields :=
      ⟨pos.val - (ι.auxCtors a c).ctorNfields, by
        have hlt := pos.isLt
        have heq := (aux.ctorArity_eq c).2
        dsimp only [st, c', aux, NestedState.ofAux] at heq ⊢
        omega⟩
    let rfd := ((E₀.get st.head).block.ctors st.sort c').recursive r
    (∃ a' : Fin ι.nnested,
      (ι.auxCtors a c).ihTarget f = .inr a' ∧
      NestedRecTargetMatches S st c' r (auxIdx a')) ∧
    ∃ (harity : (st.sig.ctors st.sort c').recursiveArity r = (ι.auxCtors a c).ihArity f),
      let hbase : ι.nparams + (st.sig.ctors st.sort c').nfields ≤ nF := by
        have heq := (aux.ctorArity_eq c).1
        dsimp only [st, c', aux, nF, NestedState.ofAux] at heq ⊢
        omega
      let Δ_r : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels nF (nF + (ι.auxCtors a c).ihArity f) :=
        (Ctx.renameN (Fin.castLE hbase) (st.substTele₂ rfd.tele)).castEnd (by omega)
      TeleEqNoRec E₀ I Γ_F Δ_r (ac.ihTele f) ∧
      ∃ (hidxR : NestedTarget.nindices S tgt =
            st.sig.allNindices ((st.sig.ctors st.sort c').recursiveTarget r))
        (hidxIh : NestedTarget.nindices S tgt = ι.allNindices ((ι.auxCtors a c).ihTarget f)),
        NestedTarget.IdxEqNoRec S (by omega) (Γ_F ++ Δ_r) tgt
          (fun i => (st.substParams₂ ((rfd.indices (i.cast hidxR)).instSelf st.head)).rename
            (wkInsertCastRen hbase harity))
          (fun i => ac.ihIndices f (i.cast hidxIh))

/-- Zero-level structural witnesses for a nested inductive block `I` over `E₀`,
required in `Inductive.NestedSupported₀` whenever `∃ ls, I.level{ls}.eval ![] = 0`. -/
structure NestedZeroGraph {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (auxIdx : Fin ι.nnested → Fin nStates)
    (hvalid : ∀ k, NestedStateValid₀ (E₀ := E₀) (I := I) S (S k))
    (haux : ∀ a, S (auxIdx a) = NestedState.ofAux I a) : Prop where
  /-- Every ordinary child targeting a state `.inr k'` has `DefeqNoRec`-typed indices. -/
  idxTyping : ∀ (k : Fin nStates) (c : Fin ((S k).sig.nctors (S k).sort))
      (fd : Fin ((S k).sig.ctors (S k).sort c).nfields)
      (his : ((hvalid k).ctors c).isChild fd = true)
      (k' : Fin nStates)
      (htgt : (((hvalid k).ctors c).ordChild fd his).target = .inr k'),
      let pf := ((hvalid k).ctors c).ordChild fd his
      NestedTarget.IdxEqNoRec S (by omega)
        ((S k).ctorOrdCtx c fd.val (Nat.le_of_lt fd.isLt) ++
          pf.tele.map (Sigs.Prefix.step (sig := .inductive ι) .refl))
        (.inr k')
        (fun i => (pf.indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))).map (.step .refl))
        (fun i => (pf.indices (i.cast (congrArg (NestedTarget.nindices S) htgt.symm))).map (.step .refl))
  /-- Distinct states in `S` represent distinct container instances. -/
  injective : Function.Injective S
  /-- Ranking function for strong induction on container instances: every unbacked edge
  strictly decreases `rank`. -/
  rank : ∃ rank : Fin nStates → Nat,
    ∀ (k₀ : Fin nStates),
      -- Primary family members `S k = (S k₀).fam (.inl s₁)`: all native recursive edges are
      -- automatically backed by `S k₀` at `.inl s₁`; every ordinary child edge decreases `rank`.
      (∀ (s₁ : Fin (S k₀).sig.nsorts) (k : Fin nStates) (hSk : S k = (S k₀).fam (.inl s₁))
         (c : Fin ((S k₀).sig.nctors s₁)),
         let hc := (hSk ▸ hvalid k).ctors c
         ∀ (fd : Fin ((S k₀).sig.ctors s₁ c).nfields) (his : hc.isChild fd = true)
           (k' : Fin nStates), (hc.ordChild fd his).target = .inr k' →
           rank k' < rank k₀) ∧
      -- Auxiliary family members `S k = (S k₀).fam (.inr a₁)`: every ordinary-child or native-
      -- recursive edge is either backed by an `(M8)` slot of `S k₀` at `(a₁, c₁)`, or decreases `rank`.
      (∀ (a₁ : Fin (S k₀).sig.nnested) (k : Fin nStates) (hSk : S k = (S k₀).fam (.inr a₁))
         (c₁ : Fin ((S k₀).sig.auxNctors a₁)),
         let aux₁ := (E₀.get (S k₀).head).block.auxSorts a₁
         let c' := c₁.cast aux₁.nctors_eq.symm
         let hc := (hSk ▸ hvalid k).ctors c'
         (∀ (fd : Fin ((S k₀).fam (.inr a₁) |>.sig.ctors ((S k₀).fam (.inr a₁)).sort c').nfields)
            (his : hc.isChild fd = true) (k' : Fin nStates)
            (htgt : (hc.ordChild fd his).target = .inr k'),
            NestedOrdEdgeBacked S (S k₀) a₁ c₁ (hc.ordChild fd his) k' htgt ∨
            rank k' < rank k₀) ∧
         (∀ (r : Fin ((S k₀).fam (.inr a₁) |>.sig.ctors ((S k₀).fam (.inr a₁)).sort c').nrecFields)
            (k' : Fin nStates),
            NestedRecTargetMatches S ((S k₀).fam (.inr a₁)) c' r k' →
            NestedRecEdgeBacked S (S k₀) a₁ c₁ r k' ∨
            rank k' < rank k₀))
  /-- Every `(M8)` IH slot of the new block `I` matches a child or native recursive field
  of its auxiliary container state. -/
  ihChild : ∀ (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) (f : Fin (ι.auxCtors a c).nIhs),
    NestedIhChild S auxIdx hvalid haux a c f

/-- Generalized calculus-level admission certificate for a genuinely nested inductive block `I`
over `E₀`, covering both positive-level and vanishing-level (`Prop`, `Sort u`, `imax`) blocks. -/
structure Inductive.NestedSupported₀ (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) : Prop where
  ordSmall : ∀ s c f, I.LevelOK ((I.ctors s c).ordinary f).level
  recSmall : ∀ s c r,
    TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive r).tele
  recIdxNoHere : ∀ s c r i,
    ∃ e₀ : Expr ζ₀ ι.nlevels
        (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)
  primAuxParamsUniform : ∀ s c r (a : Fin ι.nnested),
    (ι.ctors s c).recursiveTarget r = .inr a →
    ∀ q, ((I.auxSorts a).params q).SelfUniform le_rfl
  graph : ∃ (nStates : Nat) (S : Fin nStates → NestedState E₀ I)
      (auxIdx : Fin ι.nnested → Fin nStates)
      (hvalid : ∀ k, NestedStateValid₀ (E₀ := E₀) (I := I) S (S k))
      (haux : ∀ a, S (auxIdx a) = NestedState.ofAux I a),
      (∃ ls : Fin ι.nlevels → Level 0, I.level{ls}.eval ![] = 0) →
        NestedZeroGraph (E₀ := E₀) (I := I) S auxIdx hvalid haux

/-- Every positive-level `Inductive.NestedSupported` certificate yields `Inductive.NestedSupported₀`. -/
theorem Inductive.NestedSupported.toNestedSupported₀ (h : I.NestedSupported E₀) :
    I.NestedSupported₀ E₀ where
  ordSmall := h.ordSmall
  recSmall := h.recSmall
  recIdxNoHere := h.recIdxNoHere
  primAuxParamsUniform := h.primAuxParamsUniform
  graph := by
    obtain ⟨nStates, S, auxIdx, hvalid, haux⟩ := h.graph
    refine ⟨nStates, S, auxIdx, fun k => (hvalid k).toNestedStateValid₀, haux, fun ⟨ls, hzero⟩ => ?_⟩
    have hpos := h.levelPos (Level.eval ![] ∘ ls)
    rw [Level.eval_succ, Level.eval_zero] at hpos
    rw [Level.eval_inst] at hzero
    omega

end NestedSupportedDefs

theorem Expr.instSelf_liftSelf_step {ζ₀ : Sigs} {sig₀ : Sig} {ℓ n : Nat}
    (e : Expr (ζ₀.snoc sig₀) ℓ n) :
    (e.mapHead ((Sigs.Prefix.step (sig := sig₀) .refl).toHeadRen.liftSelf sig₀)).instSelf .here = e := by
  have h := Expr.instSelf_prefix_liftSelf (sig₀ := sig₀) (pre₀ := .refl) e
  have h1 : Head.map (Sigs.Prefix.refl (ζ := ζ₀.snoc sig₀)) (Head.here (sig := sig₀)) = .here := by
    change (Head.functor sig₀).map (𝟙 (ζ₀.snoc sig₀)) Head.here = Head.here
    exact (Head.functor sig₀).map_id_apply (ζ₀.snoc sig₀) Head.here
  have h2 : Expr.map Sigs.Prefix.refl e = e := (Expr.functor ℓ n).map_id_apply _ e
  simpa only [Sigs.Prefix.trans, h1, h2] using h

end Metalean
