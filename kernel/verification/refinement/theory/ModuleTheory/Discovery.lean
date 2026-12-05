module

public import ModuleTheory.Placement
public import ModuleTheory.Capture

/-! # Nested discovery keyed by resolved occurrences -/

@[expose] public section

namespace Leap.ModuleTheory

open Leap.SessionTheory
open Leap.EndStatement (RawUniv rawUnivSubst)

/-- A discovery operand is a resolved declaration or an allocated private family. -/
inductive ResolvedHead where
  | occurrence (o : Placement)
  | privateFamily (ordinal : Nat)
  deriving DecidableEq

def ResolvedHead.map (φ : Placement → Placement) : ResolvedHead → ResolvedHead
  | .occurrence o => .occurrence (φ o)
  | .privateFamily i => .privateFamily i

theorem ResolvedHead.map_injective {φ : Placement → Placement} (injective : Function.Injective φ) :
    Function.Injective (ResolvedHead.map φ) := by
  intro x y eq
  cases x <;> cases y <;> simp only [ResolvedHead.map, ResolvedHead.occurrence.injEq,
    ResolvedHead.privateFamily.injEq, reduceCtorEq] at eq
  · exact congrArg ResolvedHead.occurrence (injective eq)
  · exact congrArg ResolvedHead.privateFamily eq

inductive ResolvedExpr where
  | bound (idx : Nat)
  | sort (u : RawUniv)
  | const (head : ResolvedHead) (us : List RawUniv)
  | app (f a : ResolvedExpr)
  | lam (ty body : ResolvedExpr)
  | pi (ty body : ResolvedExpr)
  | letE (ty val body : ResolvedExpr)
  | proj (owner : ResolvedHead) (idx : Nat) (receiver : ResolvedExpr)
  | natLit (n : Nat)
  | strLit (text : String)
  deriving DecidableEq

def ResolvedExpr.map (φ : Placement → Placement) : ResolvedExpr → ResolvedExpr
  | .bound idx => .bound idx
  | .sort u => .sort u
  | .const head us => .const (head.map φ) us
  | .app f a => .app (f.map φ) (a.map φ)
  | .lam ty body => .lam (ty.map φ) (body.map φ)
  | .pi ty body => .pi (ty.map φ) (body.map φ)
  | .letE t v b => .letE (t.map φ) (v.map φ) (b.map φ)
  | .proj o i receiver => .proj (o.map φ) i (receiver.map φ)
  | .natLit n => .natLit n
  | .strLit text => .strLit text

def ResolvedExpr.spine : ResolvedExpr → ResolvedExpr × List ResolvedExpr
  | .app f a =>
    let (head, args) := f.spine
    (head, args ++ [a])
  | e => (e, [])

def ResolvedExpr.peelPis : Nat → ResolvedExpr → Option ResolvedExpr
  | 0, e => some e
  | n + 1, .pi _ body => body.peelPis n
  | _ + 1, _ => none

def ResolvedExpr.mentions (heads : List ResolvedHead) : ResolvedExpr → Bool
  | .const head _ => heads.contains head
  | .app f a => f.mentions heads || a.mentions heads
  | .lam ty b | .pi ty b => ty.mentions heads || b.mentions heads
  | .letE ty v b => ty.mentions heads || v.mentions heads || b.mentions heads
  | .proj o _ receiver => heads.contains o || receiver.mentions heads
  | _ => false

theorem ResolvedExpr.spine_map (φ : Placement → Placement) (e : ResolvedExpr) :
    (e.map φ).spine = ((e.spine.1).map φ, e.spine.2.map (map φ)) := by
  cases e with
  | app f a =>
    simp only [map, spine, spine_map φ f, List.map_append, List.map_cons, List.map_nil]
  | bound _ | sort _ | const _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
    rfl

theorem ResolvedExpr.peelPis_map (φ : Placement → Placement) (n : Nat) (e : ResolvedExpr) :
    (e.map φ).peelPis n = (e.peelPis n).map (map φ) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    cases e <;> simp only [map, peelPis, Option.map_none, ih]

theorem ResolvedExpr.mentions_map {φ : Placement → Placement}
    (injective : Function.Injective φ) (heads : List ResolvedHead) (e : ResolvedExpr) :
    (e.map φ).mentions (heads.map (ResolvedHead.map φ)) = e.mentions heads := by
  have contains (head : ResolvedHead) : (heads.map (ResolvedHead.map φ)).contains (head.map φ) =
      heads.contains head := by
    have atHead : head.map φ ∈ heads.map (ResolvedHead.map φ) ↔ head ∈ heads := by
      constructor
      · intro h
        obtain ⟨prior, hPrior, hEq⟩ := List.mem_map.mp h
        exact (ResolvedHead.map_injective injective hEq) ▸ hPrior
      · intro h
        exact List.mem_map_of_mem h
    simp only [List.contains_eq_mem, atHead]
  induction e <;> simp only [map, mentions, *]

/-- Lift free de Bruijn indices `≥ cutoff` in a `ResolvedExpr` by `amount`. -/
def ResolvedExpr.lift (amount cutoff : Nat) : ResolvedExpr → ResolvedExpr
  | .bound idx => .bound (if idx < cutoff then idx else idx + amount)
  | .sort u => .sort u
  | .const nm us => .const nm us
  | .app f a => .app (ResolvedExpr.lift amount cutoff f) (ResolvedExpr.lift amount cutoff a)
  | .lam t b => .lam (ResolvedExpr.lift amount cutoff t) (ResolvedExpr.lift amount (cutoff + 1) b)
  | .pi t b => .pi (ResolvedExpr.lift amount cutoff t) (ResolvedExpr.lift amount (cutoff + 1) b)
  | .letE t v b =>
    .letE (ResolvedExpr.lift amount cutoff t) (ResolvedExpr.lift amount cutoff v)
      (ResolvedExpr.lift amount (cutoff + 1) b)
  | .proj o i s => .proj o i (ResolvedExpr.lift amount cutoff s)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

/-- Instantiate a container constructor body (with `q := ds.length` leading container parameters
already peeled) at level vector `ls` and parameter expressions `ds` (each abstracted over outer
block parameters `P`), under `depth` constructor-local binders. -/
def ResolvedExpr.instParams (pNames : List Lean.Name) (ls : List RawUniv) (ds : List ResolvedExpr)
    (depth : Nat) : ResolvedExpr → ResolvedExpr
  | .bound idx =>
    if idx < depth then .bound idx
    else if idx < depth + ds.length then
      let paramIdx := ds.length - 1 - (idx - depth)
      ResolvedExpr.lift depth 0 (ds[paramIdx]?.getD (.bound idx))
    else .bound idx
  | .sort u => .sort (rawUnivSubst pNames ls u)
  | .const nm us => .const nm (us.map (rawUnivSubst pNames ls))
  | .app f a =>
    .app (ResolvedExpr.instParams pNames ls ds depth f) (ResolvedExpr.instParams pNames ls ds depth a)
  | .lam t b =>
    .lam (ResolvedExpr.instParams pNames ls ds depth t) (ResolvedExpr.instParams pNames ls ds (depth + 1) b)
  | .pi t b =>
    .pi (ResolvedExpr.instParams pNames ls ds depth t) (ResolvedExpr.instParams pNames ls ds (depth + 1) b)
  | .letE t v b =>
    .letE (ResolvedExpr.instParams pNames ls ds depth t)
      (ResolvedExpr.instParams pNames ls ds depth v)
      (ResolvedExpr.instParams pNames ls ds (depth + 1) b)
  | .proj o i s => .proj o i (ResolvedExpr.instParams pNames ls ds depth s)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

/-- Abstract a container parameter argument `d` over outer block parameters `P` (`np` binders)
when `d` occurs under `ctorBinders` constructor-local binders and `innerBinders` binders internal
to `d` (`ideas/inductive-admission.md` §§6–7 lines 189 & 205). Returns `none` if `d` references
any local bound since `P` or any out-of-scope index. -/
def ResolvedExpr.abstractParam (np ctorBinders innerBinders : Nat) : ResolvedExpr → Option ResolvedExpr
  | .bound idx =>
    if idx < innerBinders then some (.bound idx)
    else if idx < innerBinders + ctorBinders then none
    else if idx < innerBinders + ctorBinders + np then some (.bound (idx - ctorBinders))
    else none
  | .sort u => some (.sort u)
  | .const nm us => some (.const nm us)
  | .app f a => do
    let f' ← ResolvedExpr.abstractParam np ctorBinders innerBinders f
    let a' ← ResolvedExpr.abstractParam np ctorBinders innerBinders a
    some (.app f' a')
  | .lam t b => do
    let t' ← ResolvedExpr.abstractParam np ctorBinders innerBinders t
    let b' ← ResolvedExpr.abstractParam np ctorBinders (innerBinders + 1) b
    some (.lam t' b')
  | .pi t b => do
    let t' ← ResolvedExpr.abstractParam np ctorBinders innerBinders t
    let b' ← ResolvedExpr.abstractParam np ctorBinders (innerBinders + 1) b
    some (.pi t' b')
  | .letE t v b => do
    let t' ← ResolvedExpr.abstractParam np ctorBinders innerBinders t
    let v' ← ResolvedExpr.abstractParam np ctorBinders innerBinders v
    let b' ← ResolvedExpr.abstractParam np ctorBinders (innerBinders + 1) b
    some (.letE t' v' b')
  | .proj o i s => do
    let s' ← ResolvedExpr.abstractParam np ctorBinders innerBinders s
    some (.proj o i s')
  | .natLit n => some (.natLit n)
  | .strLit s => some (.strLit s)

theorem ResolvedExpr.lift_map (φ : Placement → Placement) (e : ResolvedExpr) (amount cutoff : Nat) :
    (e.lift amount cutoff).map φ = (e.map φ).lift amount cutoff := by
  induction e generalizing cutoff <;> simp only [lift, map, *]

theorem ResolvedExpr.instParams_map (φ : Placement → Placement) (e : ResolvedExpr)
    (ps : List Lean.Name) (us : List RawUniv) (args : List ResolvedExpr) (depth : Nat) :
    (instParams ps us args depth e).map φ =
      instParams ps us (args.map (map φ)) depth (e.map φ) := by
  induction e generalizing depth with
  | bound i =>
    simp only [instParams, map, List.length_map]
    split
    · rfl
    · split
      · rw [lift_map, List.getElem?_map]
        cases args[args.length - 1 - (i - depth)]? <;> rfl
      · rfl
  | sort _ | const _ _ | natLit _ | strLit _ => rfl
  | app _ _ ihf iha => simp only [instParams, map, ihf, iha]
  | lam _ _ iht ihb | pi _ _ iht ihb => simp only [instParams, map, iht, ihb]
  | letE _ _ _ iht ihv ihb => simp only [instParams, map, iht, ihv, ihb]
  | proj _ _ _ ih => simp only [instParams, map, ih]

theorem ResolvedExpr.abstractParam_map (φ : Placement → Placement) (e : ResolvedExpr) (np cb ib : Nat) :
    abstractParam np cb ib (e.map φ) = (abstractParam np cb ib e).map (map φ) := by
  induction e generalizing ib with
  | bound i =>
    simp only [abstractParam, map]
    split <;> try rfl
    split <;> try rfl
    split <;> rfl
  | sort _ | const _ _ | natLit _ | strLit _ => rfl
  | app f a ihf iha =>
    simp only [abstractParam, map, ihf, iha]
    cases abstractParam np cb ib f <;> cases abstractParam np cb ib a <;> rfl
  | lam ty b iht ihb | pi ty b iht ihb =>
    simp only [abstractParam, map, iht, ihb]
    cases abstractParam np cb ib ty <;> cases abstractParam np cb (ib + 1) b <;> rfl
  | letE ty v b iht ihv ihb =>
    simp only [abstractParam, map, iht, ihv, ihb]
    cases abstractParam np cb ib ty <;> cases abstractParam np cb ib v <;>
      cases abstractParam np cb (ib + 1) b <;> rfl
  | proj _ _ receiver ih =>
    simp only [abstractParam, map, ih]
    cases abstractParam np cb ib receiver <;> rfl

end Leap.ModuleTheory
