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

/-- Take the length-`k` prefix of a telescope `Δ : Ctx ζ ℓ a (a + n)`. -/
def Ctx.takePrefix {ζ : Sigs} {ℓ a : Nat} : {b : Nat} → Ctx ζ ℓ a b → (k : Nat) → a + k ≤ b → Ctx ζ ℓ a (a + k)
  | _, Δ, k, hk =>
    if h : a + k = _ then h ▸ Δ
    else match Δ with
      | .nil => absurd hk (by omega)
      | .snoc Δ' _ => Δ'.takePrefix k (by omega)

/-- Index-telescope context of state `st` at prefix length `k`, in `E₀.snoc (.inductive I)`. -/
def NestedState.idxCtx (st : NestedState E₀ I)
    (k : Nat) (hk : k ≤ st.sig.nindices st.sort) :
    Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 (ι.nparams + k) :=
  let I_st := (E₀.get st.head).block
  I.params.map (.step (sig := .inductive ι) .refl) ++
    Ctx.substN st.params k ((((I_st.indices st.sort).takePrefix k (Nat.add_le_add_left hk _)).map (.step .refl)){st.levels})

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
  indicesAvoids : ∀ i, (indices i).avoidsVar (childAvoidMask (ι := ι) isChild f.val arity (Nat.le_of_lt f.isLt))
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
      st.substParams (((E₀.get st.head).block.ctors st.sort c).targetIndices i) = ti₀.map (.step .refl) ∧
      ti₀.avoidsVar (childAvoidMask (ι := ι) isChild (st.sig.ctors st.sort c).nfields 0 le_rfl)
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
        r₀.map (.step .refl) ∧
      r₀.avoidsVar (childAvoidMask (ι := ι) isChild (st.sig.ctors st.sort c).nfields
        ((st.sig.ctors st.sort c).recursiveArity r) le_rfl)
  recTarget : ∀ r : Fin (st.sig.ctors st.sort c).nrecFields,
    ∃ k' : Fin nStates, NestedRecTargetMatches S st c r k'

/-- Positive-presentation certificate for one container state `st` in `S`. -/
structure NestedStateValid {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (st : NestedState E₀ I) where
  paramsUniform : ∀ q, (st.params q).SelfUniform le_rfl
  paramsTyping : ∀ q, DefeqNoRec E₀ I (I.params.map (.step .refl))
    (st.params q) (st.params q)
    (((E₀.snoc (.inductive I)).get (.there st.head)).block.paramType st.levels st.params q)
  idxDomainsIndependent : ∀ i : Fin (st.sig.nindices st.sort),
    ∃ dom₀ : Expr ζ₀ ι.nlevels (ι.nparams + i.val),
      TypeEqNoRec E₀ I (st.idxCtx i.val (Nat.le_of_lt i.isLt))
        (st.substParams (((E₀.get st.head).block.indices st.sort).proj i))
        (dom₀.map (.step .refl))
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
recursive indices (`recIdxNoHere`), and a finite closed positive presentation graph covering
every advertised auxiliary view with `1 ≤ L_st ≤ I.level` on nonempty states. Nothing is claimed
for nested blocks that can live at level zero (such as `Prop` or `Sort u`). -/
structure Inductive.NestedSupported (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) : Prop where
  levelPos : Level.succ .zero ≤ I.level
  ordSmall : ∀ s c f, I.LevelOK ((I.ctors s c).ordinary f).level
  recSmall : ∀ s c r,
    TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive r).tele
  recIdxNoHere : ∀ s c r i,
    ∃ e₀ : Expr ζ₀ ι.nlevels
        (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity r),
      ((I.ctors s c).recursive r).indices i = e₀.map (.step .refl)
  graph : ∃ (nStates : Nat) (S : Fin nStates → NestedState E₀ I)
      (auxIdx : Fin ι.nnested → Fin nStates)
      (_ : ∀ k, NestedStateValid (E₀ := E₀) (I := I) S (S k)),
      ∀ a, S (auxIdx a) = NestedState.ofAux I a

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
