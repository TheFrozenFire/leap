/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Helpers
import Std.Data.HashMap.Lemmas

/-!
# Memoised Store and Hashable/LawfulBEq Keys (Stage 3)

Provides:
1. `LawfulBEq`, `Hashable`, and `LawfulHashable` for `KExpr`, `VEnv`, `VHead`, and `Val`.
2. `Store`: exact-key `Std.HashMap` caches for `eval`, `whnf`, `inferVal`, `inferOnly`, `infer`,
   and strong `equal` (enabling root equality-cache hits at opened lambda bodies = removable check #4).
3. `StoreM` monadic combinators (`mapMStore`, `foldlMStore`, `foldrSpineMStore`, `all2ArrStore`,
   `all2ListStore`, `checkTeleStore`) and their invariant-preserving soundness lemmas.
4. `StoreInv`, its empty/lookup/insertion lemmas, and compositional `StorePres`/`ConvPres` rules.
-/

@[expose] public section

namespace Metalean.Checker.Value

open Metalean.Checker.Fast (FLevel)

/-! ### `LawfulBEq`, `Hashable`, and `LawfulHashable` for `KExpr`, `VEnv`, `VHead`, `Val` -/

instance : LawfulBEq KExpr where
  eq_of_beq h := KExpr.eq_of_beq h
  rfl {a} := KExpr.beq_refl a

def KExpr.hash (e : KExpr) : UInt64 := e.cachedHash

instance : Hashable KExpr := ⟨KExpr.cachedHash⟩

instance : LawfulHashable KExpr where
  hash_eq a b h := by rw [eq_of_beq h]

instance : LawfulBEq VEnv where
  eq_of_beq h := VEnv.eq_of_beq h
  rfl {a} := VEnv.beq_refl a

instance : LawfulBEq VHead where
  eq_of_beq h := VHead.eq_of_beq h
  rfl {a} := VHead.beq_refl a

instance : LawfulBEq Val where
  eq_of_beq h := Val.eq_of_beq h
  rfl {a} := Val.beq_refl a

def VEnv.hash (ρ : VEnv) : UInt64 := ρ.cachedHash

def VHead.hash (vh : VHead) : UInt64 := vh.cachedHash

def Val.hash (v : Val) : UInt64 := v.cachedHash

instance : Hashable VEnv := ⟨VEnv.cachedHash⟩
instance : Hashable VHead := ⟨VHead.cachedHash⟩
instance : Hashable Val := ⟨Val.cachedHash⟩

instance : LawfulHashable VEnv where
  hash_eq a b h := by rw [eq_of_beq h]

instance : LawfulHashable VHead where
  hash_eq a b h := by rw [eq_of_beq h]

instance : LawfulHashable Val where
  hash_eq a b h := by rw [eq_of_beq h]

/-! ### Flat runtime local context (`VCtx`) -/

/-- Runtime local context mapping de Bruijn level `lvl` to its evaluated type `tys[lvl]`.
Keeping types out of `VHead.var` prevents exponential value duplication in deep telescopes;
carrying an incremental `cachedHash` makes hashing a `VCtx` O(1). -/
structure VCtx where
  tys : Array Val
  cachedHash : UInt64

def VCtx.empty : VCtx := ⟨#[], 14695981039346656037⟩

instance : Inhabited VCtx := ⟨VCtx.empty⟩

@[inline] def VCtx.size (ctx : VCtx) : Nat := ctx.tys.size

@[simp] theorem VCtx.size_empty : VCtx.empty.size = 0 := rfl

def VCtx.push (ctx : VCtx) (ty : Val) : VCtx :=
  ⟨ctx.tys.push ty, mixHash ctx.cachedHash (Val.hash ty)⟩

@[simp] theorem VCtx.size_push (ctx : VCtx) (ty : Val) : (ctx.push ty).size = ctx.size + 1 :=
  Array.size_push ty

def VCtx.beq (a b : VCtx) : Bool :=
  a.cachedHash == b.cachedHash && Val.beqArr a.tys b.tys

instance : BEq VCtx := ⟨VCtx.beq⟩

instance : LawfulBEq VCtx where
  eq_of_beq {a b} h := by
    cases a; cases b
    simp only [BEq.beq, VCtx.beq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, Val.eq_of_beqArr h.2]
  rfl {a} := by
    cases a
    simp [BEq.beq, VCtx.beq, Val.beqArr_refl]

instance : Hashable VCtx := ⟨VCtx.cachedHash⟩

instance : LawfulHashable VCtx where
  hash_eq a b h := by rw [eq_of_beq h]

/-- Representation of a runtime local context `vctx` by a core context `Γ` in `E`. -/
def VCtxRep {ζ : Sigs} (E : Env ζ) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) (vctx : VCtx) : Prop :=
  ∃ hsz : vctx.tys.size = n,
    ∀ (lvl : Nat) (hlt : lvl < n),
      ∃ T : Expr ζ ℓ n,
        Val.Rep E Γ (vctx.tys[lvl]'(hsz.symm ▸ hlt)) T ∧
        E[Γ] ⊢ Γ.get ⟨lvl, hlt⟩ ≡ T typ

theorem VCtxRep.empty {ζ : Sigs} {E : Env ζ} {ℓ : Nat} :
    VCtxRep E (.nil : Ctx ζ ℓ 0 0) VCtx.empty :=
  ⟨rfl, fun _ h => by omega⟩

theorem VCtxRep.push {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {vctx : VCtx} {vd : Val} {D : Expr ζ ℓ n}
    (hΓD : E[Γ.snoc D] ⊢ ok)
    (hctx : VCtxRep E Γ vctx) (hd : Val.Rep E Γ vd D) :
    VCtxRep E (Γ.snoc D) (vctx.push vd) := by
  obtain ⟨hsz, hget⟩ := hctx
  have hsnoc : Γ.snoc D = Γ ++ Ctx.snoc .nil D := rfl
  refine ⟨by simp [VCtx.push, hsz], fun lvl hlt => ?_⟩
  by_cases hlt' : lvl < n
  · obtain ⟨T, hrep, hteq⟩ := hget lvl hlt'
    refine ⟨Expr.wkLE (Nat.le_succ n) T, ?_, ?_⟩
    · have hidx : (vctx.push vd).tys[lvl]'(by simp [VCtx.push, hsz]; omega) =
          vctx.tys[lvl]'(hsz.symm ▸ hlt') :=
        Array.getElem_push_lt (by omega)
      rw [hidx, hsnoc]
      exact Val.Rep.wkLE (Nat.le_succ n) (.snoc .nil D) hrep
    · rw [hsnoc]
      have hcg : (Γ ++ Ctx.snoc .nil D).get ⟨lvl, hlt⟩ = Expr.wkLE (Nat.le_succ n) (Γ.get ⟨lvl, hlt'⟩) :=
        Ctx.get_append_wkLE (Γ := Γ) (Nat.le_succ n) (.snoc .nil D) ⟨lvl, hlt'⟩
      rw [hcg]
      exact TypeEq.wkLE (Nat.le_succ n) (.snoc .nil D) hteq
  · have hlvleq : lvl = n := by omega
    subst hlvleq
    refine ⟨Expr.wkLE (Nat.le_succ lvl) D, ?_, ?_⟩
    · have hidx : (vctx.push vd).tys[lvl]'(by simp [VCtx.push, hsz]) = vd := by
        simpa [VCtx.push, hsz] using Array.getElem_push_eq (xs := vctx.tys) (x := vd)
      rw [hidx, hsnoc]
      exact Val.Rep.wkLE (Nat.le_succ lvl) (.snoc .nil D) hd
    · cases hΓD with | snoc _ hDs =>
      obtain ⟨u, hDs⟩ := hDs
      have hDwk := Defeq.wkLE (Nat.le_succ lvl) (.snoc .nil D) hDs
      have hcg : (Γ.snoc D).get ⟨lvl, hlt⟩ = Expr.wkLE (Nat.le_succ lvl) D := by
        change (Γ.snoc D).get (Fin.last lvl) = _
        rw [Ctx.get_last]
        simp only [Expr.wk, Expr.wkFrom, Expr.wkLE]
        congr 1; funext v; exact Fin.ext (by simp [Ren.wkFrom, v.isLt])
      rw [hcg]
      exact .ofDefEq hDwk

/-! ### Pure runtime memoisation store (`Store`) and `StoreM` combinators -/

/-- Exact-key memoisation store for the value-based Lean kernel.
All keys are exact structural values (`LawfulBEq` + `LawfulHashable`).
`equalCache` stores strong definitional equalities (`ConvPost`), allowing hits directly at
opened lambda body roots (removable check #4). -/
structure Store where
  evalCache : Std.HashMap (KExpr × VEnv) Val := {}
  whnfCache : Std.HashMap (Bool × VCtx × Val) Val := {}
  inferValCache : Std.HashMap (VCtx × Val) Val := {}
  inferOnlyCache : Std.HashMap (VCtx × KExpr × VEnv) Val := {}
  inferCache : Std.HashMap (VCtx × KExpr × VEnv) Val := {}
  equalCache : Std.HashMap (VCtx × Val × Val) Unit := {}
  /-- Negative conversion cache for pairs already shown non-convertible without hitting fuel
  exhaustion (unreferenced by `StoreInv`, since returning `false` from `convM` carries no `DefEq`
  obligation). -/
  unequalCache : Std.HashMap (VCtx × Val × Val) Unit := {}
  /-- Sticky per-call flag set whenever conversion hits fuel exhaustion, probe budget exhaustion,
  or an internal `none`, preventing `withConvCache` from recording an inconclusive `false` in
  `unequalCache`. -/
  hitFuel : Bool := false
  /-- Optional step budget for speculative same-head spine probes (`some n` inside a probe,
  `none` in normal conversion, matching `kernel/src/nbe.rs::PROBE_BUDGET`). Unreferenced by
  `StoreInv`. -/
  probeLeft : Option Nat := none

instance : Inhabited Store := ⟨{}⟩

def Store.empty : Store := {}

/-- State-plus-failure monad over `Store` (plain function type for crisp proof unfolding).
`.error true` signals fuel/budget exhaustion (`.decline .unreducedOccurrence`);
`.error false` signals a definite semantic or structural failure. -/
abbrev StoreM (α : Type) := Store → Except Bool (α × Store)

def StoreM.pure {α : Type} (a : α) : StoreM α := fun st => .ok (a, st)

def StoreM.bind {α β : Type} (x : StoreM α) (f : α → StoreM β) : StoreM β :=
  fun st => match x st with | .ok (a, st') => f a st' | .error hf => .error hf

def StoreM.fail {α : Type} : StoreM α := fun _ => .error false

def StoreM.exhausted {α : Type} : StoreM α := fun _ => .error true

def StoreM.guard (b : Bool) : StoreM Unit :=
  fun st => if b then .ok ((), st) else .error false

def StoreM.guardOpt (o : Option Bool) : StoreM Unit :=
  fun st => match o with
    | some true => .ok ((), st)
    | some false => .error false
    | none => .error true

def StoreM.ofOption {α : Type} (o : Option α) : StoreM α :=
  fun st => match o with | some a => .ok (a, st) | none => .error false

def StoreM.guardConv (c : Store → Bool × Store) : StoreM Unit :=
  fun st =>
    let (res, st') := c st
    if res then .ok ((), st') else .error st'.hitFuel

instance : Monad StoreM where
  pure := StoreM.pure
  bind := StoreM.bind

theorem storeM_pure_eq_some {α : Type} {a b : α} {st st' : Store}
    (h : (Pure.pure a : StoreM α) st = .ok (b, st')) : b = a ∧ st' = st := by
  simp only [Pure.pure, StoreM.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem storeM_bind_eq_some {α β : Type} {x : StoreM α} {f : α → StoreM β}
    {st st'' : Store} {b : β}
    (h : (x >>= f) st = .ok (b, st'')) :
    ∃ a st', x st = .ok (a, st') ∧ f a st' = .ok (b, st'') := by
  change (match x st with | .ok (a, st') => f a st' | .error hf => .error hf) = .ok (b, st'') at h
  cases hx : x st with
  | error _ => rw [hx] at h; cases h
  | «ok» p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem storeM_guard_bind_eq_some {β : Type} {b : Bool} {f : Unit → StoreM β}
    {st st' : Store} {r : β}
    (h : (StoreM.guard b >>= f) st = .ok (r, st')) :
    b = true ∧ f () st = .ok (r, st') := by
  obtain ⟨u, st₁, hg, hf⟩ := storeM_bind_eq_some h
  unfold StoreM.guard at hg
  cases hb : b with
  | false => rw [hb] at hg; cases hg
  | true =>
    rw [hb] at hg
    simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hg
    cases hg.1; cases hg.2
    exact ⟨rfl, hf⟩

theorem storeM_guardOpt_bind_eq_some {β : Type} {o : Option Bool} {f : Unit → StoreM β}
    {st st' : Store} {r : β}
    (h : (StoreM.guardOpt o >>= f) st = .ok (r, st')) :
    o = some true ∧ f () st = .ok (r, st') := by
  obtain ⟨u, st₁, hg, hf⟩ := storeM_bind_eq_some h
  unfold StoreM.guardOpt at hg
  cases ho : o with
  | none => rw [ho] at hg; cases hg
  | some b =>
    rw [ho] at hg
    cases b with
    | false => cases hg
    | true =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at hg
      cases hg.1; cases hg.2
      exact ⟨rfl, hf⟩

theorem storeM_ofOption_bind_eq_some {α β : Type} {o : Option α} {f : α → StoreM β}
    {st st' : Store} {r : β}
    (h : (StoreM.ofOption o >>= f) st = .ok (r, st')) :
    ∃ a, o = some a ∧ f a st = .ok (r, st') := by
  obtain ⟨a, st₁, ho, hf⟩ := storeM_bind_eq_some h
  unfold StoreM.ofOption at ho
  cases hopt : o with
  | none => rw [hopt] at ho; cases ho
  | some a₀ =>
    rw [hopt] at ho
    simp only [Except.ok.injEq, Prod.mk.injEq] at ho
    cases ho.1; cases ho.2
    exact ⟨a, rfl, hf⟩

theorem storeM_guardConv_bind_eq_some {β : Type} {c : Store → Bool × Store}
    {f : Unit → StoreM β} {st st'' : Store} {r : β}
    (h : (StoreM.guardConv c >>= f) st = .ok (r, st'')) :
    ∃ st', c st = (true, st') ∧ f () st' = .ok (r, st'') := by
  obtain ⟨u, st₁, hg, hf⟩ := storeM_bind_eq_some h
  unfold StoreM.guardConv at hg
  cases hc : c st with
  | mk res st' =>
    rw [hc] at hg; dsimp only at hg
    cases res with
    | false => simp at hg
    | true =>
      simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hg
      cases hg.2
      exact ⟨st₁, rfl, hf⟩

theorem storeM_fail_ne_some {α : Type} {st st' : Store} {a : α}
    (h : (StoreM.fail : StoreM α) st = .ok (a, st')) : False := by
  cases h

theorem storeM_exhausted_ne_some {α : Type} {st st' : Store} {a : α}
    (h : (StoreM.exhausted : StoreM α) st = .ok (a, st')) : False := by
  cases h

/-- Map a stateful fallible operation over an array, threading `Store`. -/
def mapMStore {α β : Type} (f : α → StoreM β) (xs : Array α) (st : Store) :
    Except Bool (Array β × Store) :=
  let rec go (i : Nat) (acc : Array β) (st : Store) : Except Bool (Array β × Store) :=
    if h : i < xs.size then
      match f xs[i] st with
      | .ok (b, st') => go (i + 1) (acc.push b) st'
      | .error hf => .error hf
    else .ok (acc, st)
  termination_by xs.size - i
  go 0 (Array.mkEmpty xs.size) st

theorem mapMStore_sound {α β : Type} {Inv : Store → Prop} {P : α → β → Prop}
    {f : α → StoreM β} {xs : Array α} {ys : Array β} {st st' : Store}
    (hInv : Inv st)
    (hf : ∀ x b st₁ st₂, Inv st₁ → f x st₁ = .ok (b, st₂) → P x b ∧ Inv st₂)
    (hmap : mapMStore f xs st = .ok (ys, st')) :
    ∃ hsz : ys.size = xs.size,
      (∀ (j : Nat) (hj : j < xs.size), P xs[j] (ys[j]'(hsz.symm ▸ hj))) ∧ Inv st' := by
  unfold mapMStore at hmap
  suffices hgo : ∀ (i : Nat) (hi : i ≤ xs.size) (acc : Array β) (haccSz : acc.size = i) (st₁ : Store),
      (∀ (j : Nat) (hj : j < i), P (xs[j]'(by omega)) (acc[j]'(by omega))) →
      Inv st₁ →
      mapMStore.go f xs i acc st₁ = .ok (ys, st') →
      ∃ hsz : ys.size = xs.size,
        (∀ (j : Nat) (hj : j < xs.size), P xs[j] (ys[j]'(hsz.symm ▸ hj))) ∧ Inv st' by
    exact hgo 0 (Nat.zero_le _) (Array.mkEmpty xs.size) (by simp) st (fun _ hj => by omega) hInv hmap
  intro i hi acc haccSz st₁ haccP hInv₁ hrun
  induction hrem : xs.size - i generalizing i acc st₁ with
  | zero =>
    have hieq : i = xs.size := by omega
    subst hieq
    unfold mapMStore.go at hrun
    simp only [lt_irrefl, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨haccSz, fun j hj => haccP j hj, hInv₁⟩
  | succ k ih =>
    have hilt : i < xs.size := by omega
    unfold mapMStore.go at hrun
    simp only [hilt, ↓reduceDIte] at hrun
    cases hfx : f xs[i] st₁ with
    | error _ => rw [hfx] at hrun; cases hrun
    | «ok» p =>
      rw [hfx] at hrun
      obtain ⟨hpi, hInv₂⟩ := hf xs[i] p.1 st₁ p.2 hInv₁ hfx
      refine ih (i + 1) (by omega) (acc.push p.1) (by simp [haccSz]) p.2 (fun j hj => ?_) hInv₂ hrun (by omega)
      by_cases hji : j < i
      · rw [Array.getElem_push_lt (by omega)]
        exact haccP j hji
      · have hjeq : j = i := by omega
        subst hjeq
        have hidx : (acc.push p.1)[j]'(by simp [haccSz]) = p.1 := by
          simpa [haccSz] using Array.getElem_push_eq (xs := acc) (x := p.1)
        rwa [hidx]

theorem mapMStore_eq_some {α β : Type} {Inv : Store → Prop}
    {f : α → StoreM β} {xs : Array α} {ys : Array β} {st st' : Store}
    (hInv : Inv st)
    (hf : ∀ x b s₁ s₂, Inv s₁ → f x s₁ = .ok (b, s₂) → Inv s₂)
    (hmap : mapMStore f xs st = .ok (ys, st')) :
    Inv st' ∧ ys.size = xs.size ∧
      ∀ (i : Nat) (hi : i < xs.size) (ho : i < ys.size),
        ∃ s₁ s₂, Inv s₁ ∧ Inv s₂ ∧ f xs[i] s₁ = .ok (ys[i], s₂) := by
  obtain ⟨hsz, hget, hInv'⟩ := mapMStore_sound
    (P := fun x y => ∃ s₁ s₂, Inv s₁ ∧ Inv s₂ ∧ f x s₁ = .ok (y, s₂))
    hInv (fun x b s₁ s₂ h1 hfx => ⟨⟨s₁, s₂, h1, hf x b s₁ s₂ h1 hfx, hfx⟩, hf x b s₁ s₂ h1 hfx⟩) hmap
  exact ⟨hInv', hsz, fun i hi _ => hget i hi⟩

/-- Left-fold a stateful fallible operation over an array, threading `Store`. -/
def foldlMStore {α β : Type} (f : α → β → StoreM α) (init : α) (xs : Array β) (st : Store) :
    Except Bool (α × Store) :=
  let rec go (i : Nat) (acc : α) (st : Store) : Except Bool (α × Store) :=
    if h : i < xs.size then
      match f acc xs[i] st with
      | .ok (acc', st') => go (i + 1) acc' st'
      | .error hf => .error hf
    else .ok (acc, st)
  termination_by xs.size - i
  go 0 init st

theorem foldlMStore_eq_some {α β : Type} {Inv : Store → Prop}
    {f : α → β → StoreM α} {init out : α} {xs : Array β} {st st' : Store}
    (hInv : Inv st)
    (hf : ∀ acc x acc' s₁ s₂, Inv s₁ → f acc x s₁ = .ok (acc', s₂) → Inv s₂)
    (h : foldlMStore f init xs st = .ok (out, st')) :
    Inv st' ∧
      ∃ (steps : Fin (xs.size + 1) → α) (sts : Fin (xs.size + 1) → Store),
        steps ⟨0, Nat.zero_lt_succ _⟩ = init ∧
        sts ⟨0, Nat.zero_lt_succ _⟩ = st ∧
        steps (Fin.last xs.size) = out ∧
        sts (Fin.last xs.size) = st' ∧
        (∀ i : Fin (xs.size + 1), Inv (sts i)) ∧
        ∀ i : Fin xs.size,
          f (steps i.castSucc) xs[i] (sts i.castSucc) = .ok (steps i.succ, sts i.succ) := by
  unfold foldlMStore at h
  suffices hgo : ∀ (i : Nat) (hi : i ≤ xs.size) (acc : α) (st₁ : Store),
      Inv st₁ →
      foldlMStore.go f xs i acc st₁ = .ok (out, st') →
      Inv st' ∧
        ∃ (steps : Fin (xs.size + 1) → α) (sts : Fin (xs.size + 1) → Store),
          steps ⟨i, by omega⟩ = acc ∧
          sts ⟨i, by omega⟩ = st₁ ∧
          steps (Fin.last xs.size) = out ∧
          sts (Fin.last xs.size) = st' ∧
          (∀ j : Fin (xs.size + 1), i ≤ j.val → Inv (sts j)) ∧
          ∀ j : Fin xs.size, i ≤ j.val →
            f (steps j.castSucc) xs[j] (sts j.castSucc) = .ok (steps j.succ, sts j.succ) by
    obtain ⟨hInv', steps, sts, h0, hs0, hlast, hslast, hsts, hstep⟩ :=
      hgo 0 (Nat.zero_le _) init st hInv h
    exact ⟨hInv', steps, sts, h0, hs0, hlast, hslast, fun j => hsts j (Nat.zero_le _),
      fun j => hstep j (Nat.zero_le _)⟩
  intro i hi acc st₁ hInv₁ hrun
  induction hrem : xs.size - i generalizing i acc st₁ with
  | zero =>
    have hieq : i = xs.size := by omega
    subst hieq
    unfold foldlMStore.go at hrun
    simp only [lt_irrefl, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨hInv₁, fun _ => acc, fun _ => st₁, rfl, rfl, rfl, rfl,
      fun _ _ => hInv₁, fun j hj => by omega⟩
  | succ k ih =>
    have hilt : i < xs.size := by omega
    unfold foldlMStore.go at hrun
    simp only [hilt, ↓reduceDIte] at hrun
    cases hfx : f acc xs[i] st₁ with
    | error _ => rw [hfx] at hrun; cases hrun
    | «ok» p =>
      rw [hfx] at hrun
      have hInv₂ := hf acc xs[i] p.1 st₁ p.2 hInv₁ hfx
      obtain ⟨hInv', steps, sts, hnext, hsnext, hlast, hslast, hsts, hstep⟩ :=
        ih (i + 1) (by omega) p.1 p.2 hInv₂ hrun (by omega)
      let steps' : Fin (xs.size + 1) → α := fun j => if j.val = i then acc else steps j
      let sts' : Fin (xs.size + 1) → Store := fun j => if j.val = i then st₁ else sts j
      refine ⟨hInv', steps', sts', by simp [steps'], by simp [sts'],
        by simpa [steps', Fin.val_last, show xs.size ≠ i by omega] using hlast,
        by simpa [sts', Fin.val_last, show xs.size ≠ i by omega] using hslast, ?_, ?_⟩
      · intro j hj
        by_cases hji : j.val = i
        · simp [sts', hji, hInv₁]
        · simp only [sts', hji, ↓reduceIte]
          exact hsts j (by omega)
      · intro j hj
        by_cases hji : j.val = i
        · have hjfin : j = ⟨i, hilt⟩ := Fin.ext hji
          subst hjfin
          simp only [steps', sts', Fin.val_castSucc, ↓reduceIte, Fin.val_succ,
            show ¬ (i + 1 = i) by omega]
          change f acc xs[i] st₁ = .ok (steps ⟨i + 1, by omega⟩, sts ⟨i + 1, by omega⟩)
          rw [hnext, hsnext, hfx]
        · simp only [steps', sts', Fin.val_castSucc, hji, ↓reduceIte, Fin.val_succ,
            show ¬ (j.val + 1 = i) by omega]
          exact hstep j (by omega)

/-- Apply a stateful fallible binary function to a snoc-ordered spine (oldest/rightmost first). -/
def foldrSpineMStore {α β : Type} (f : α → β → StoreM α) (init : α) :
    List β → Store → Except Bool (α × Store)
  | [], st => .ok (init, st)
  | a :: sp, st =>
    match foldrSpineMStore f init sp st with
    | .ok (acc, st₁) => f acc a st₁
    | .error hf => .error hf

theorem foldrSpineMStore_inv {α β : Type} {Inv : Store → Prop}
    {f : α → β → StoreM α} {init : α} :
    ∀ {sp : List β} {res : α} {st st' : Store},
      Inv st →
      (∀ acc x acc' st₁ st₂, Inv st₁ → f acc x st₁ = .ok (acc', st₂) → Inv st₂) →
      foldrSpineMStore f init sp st = .ok (res, st') →
      Inv st'
  | [], res, st, st', hInv, _, hfold => by
    simp only [foldrSpineMStore, Except.ok.injEq, Prod.mk.injEq] at hfold
    obtain ⟨_, rfl⟩ := hfold; exact hInv
  | a :: sp, res, st, st', hInv, hf, hfold => by
    unfold foldrSpineMStore at hfold
    cases hmid : foldrSpineMStore f init sp st with
    | error _ => rw [hmid] at hfold; cases hfold
    | «ok» p =>
      rw [hmid] at hfold
      exact hf p.1 a res p.2 st' (foldrSpineMStore_inv hInv hf hmid) hfold

/-- Pairwise stateful boolean predicate on two arrays of equal length, always preserving `Store`. -/
def all2ArrStore {α : Type} (p : α → α → Store → Bool × Store) (xs ys : Array α) (st : Store) :
    Bool × Store :=
  if h : xs.size = ys.size then
    let rec go (i : Nat) (st : Store) : Bool × Store :=
      if hi : i < xs.size then
        let (res, st₁) := p xs[i] (ys[i]'(h ▸ hi)) st
        if res then go (i + 1) st₁ else (false, st₁)
      else (true, st)
    termination_by xs.size - i
    go 0 st
  else (false, st)

theorem all2ArrStore_sound {α : Type} {Inv : Store → Prop} {P : α → α → Prop}
    {p : α → α → Store → Bool × Store} {xs ys : Array α} {st st' : Store} {res : Bool}
    (hInv : Inv st)
    (hp : ∀ x y st₁ b st₂, Inv st₁ → p x y st₁ = (b, st₂) → Inv st₂ ∧ (b = true → P x y))
    (hrun : all2ArrStore p xs ys st = (res, st')) :
    Inv st' ∧ (res = true → ∃ hsz : xs.size = ys.size,
      ∀ (i : Nat) (hi : i < xs.size), P xs[i] (ys[i]'(hsz ▸ hi))) := by
  unfold all2ArrStore at hrun
  by_cases hsz : xs.size = ys.size
  · simp only [hsz, ↓reduceDIte] at hrun
    suffices hgo : ∀ (i : Nat) (hi : i ≤ xs.size) (st₁ : Store),
        Inv st₁ →
        all2ArrStore.go p xs ys hsz i st₁ = (res, st') →
        Inv st' ∧ (res = true → ∀ (j : Nat) (hj : j < xs.size), i ≤ j → P xs[j] (ys[j]'(hsz ▸ hj))) by
      obtain ⟨hInv', hAll⟩ := hgo 0 (Nat.zero_le _) st hInv hrun
      exact ⟨hInv', fun hres => ⟨hsz, fun j hj => hAll hres j hj (Nat.zero_le _)⟩⟩
    intro i hi st₁ hInv₁ hrun'
    induction hrem : xs.size - i generalizing i st₁ with
    | zero =>
      have hieq : i = xs.size := by omega
      subst hieq
      unfold all2ArrStore.go at hrun'
      simp only [lt_irrefl, ↓reduceDIte, Prod.mk.injEq] at hrun'
      obtain ⟨_, rfl⟩ := hrun'
      exact ⟨hInv₁, fun _ j hj hge => by omega⟩
    | succ k ih =>
      have hilt : i < xs.size := by omega
      unfold all2ArrStore.go at hrun'
      simp only [hilt, ↓reduceDIte] at hrun'
      cases hpi : p xs[i] (ys[i]'(hsz ▸ hilt)) st₁ with
      | mk b st₂ =>
        rw [hpi] at hrun'
        dsimp only at hrun'
        obtain ⟨hInv₂, hPb⟩ := hp xs[i] (ys[i]'(hsz ▸ hilt)) st₁ b st₂ hInv₁ hpi
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hrun'
          obtain ⟨rfl, rfl⟩ := hrun'
          exact ⟨hInv₂, fun h => by cases h⟩
        | true =>
          simp only [↓reduceIte] at hrun'
          obtain ⟨hInv', hRest⟩ := ih (i + 1) (by omega) st₂ hInv₂ hrun' (by omega)
          refine ⟨hInv', fun hres j hj hge => ?_⟩
          by_cases hjeq : j = i
          · subst hjeq; exact hPb rfl
          · exact hRest hres j hj (by omega)
  · simp only [hsz, ↓reduceDIte, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨hInv, fun h => by cases h⟩

theorem all2ArrStore_eq_true {α : Type} {Inv : Store → Prop}
    {p : α → α → Store → Bool × Store} {xs ys : Array α} {st st' : Store}
    (hInv : Inv st)
    (hp : ∀ x y s₁ b s₂, Inv s₁ → p x y s₁ = (b, s₂) → Inv s₂)
    (hrun : all2ArrStore p xs ys st = (true, st')) :
    Inv st' ∧ xs.size = ys.size ∧
      ∀ (i : Nat) (hi₁ : i < xs.size) (hi₂ : i < ys.size),
        ∃ s₁ s₂, Inv s₁ ∧ Inv s₂ ∧ p xs[i] ys[i] s₁ = (true, s₂) := by
  obtain ⟨hInv', hall⟩ := all2ArrStore_sound
    (P := fun x y => ∃ s₁ s₂, Inv s₁ ∧ Inv s₂ ∧ p x y s₁ = (true, s₂))
    hInv (fun x y s₁ b s₂ h1 hpx => ⟨hp x y s₁ b s₂ h1 hpx,
      fun hb => ⟨s₁, s₂, h1, hp x y s₁ b s₂ h1 hpx, hb ▸ hpx⟩⟩) hrun
  obtain ⟨hsz, hget⟩ := hall rfl
  exact ⟨hInv', hsz, fun i hi₁ _ => hget i hi₁⟩

/-- Core pairwise stateful boolean predicate on two lists, head-to-tail. -/
def all2ListStoreCore {α : Type} (p : α → α → Store → Bool × Store) :
    List α → List α → Store → Bool × Store
  | [], [], st => (true, st)
  | x :: xs, y :: ys, st =>
    let (res, st₁) := p x y st
    if res then all2ListStoreCore p xs ys st₁ else (false, st₁)
  | _, _, st => (false, st)

theorem all2ListStoreCore_sound {α : Type} {Inv : Store → Prop} {P : α → α → Prop}
    {p : α → α → Store → Bool × Store} :
    ∀ {xs ys : List α} {st st' : Store} {res : Bool},
      Inv st →
      (∀ x y st₁ b st₂, Inv st₁ → p x y st₁ = (b, st₂) → Inv st₂ ∧ (b = true → P x y)) →
      all2ListStoreCore p xs ys st = (res, st') →
      Inv st' ∧ (res = true → List.Forall₂ P xs ys)
  | [], [], st, st', res, hInv, _, hrun => by
    simp only [all2ListStoreCore, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨hInv, fun _ => .nil⟩
  | x :: xs, y :: ys, st, st', res, hInv, hp, hrun => by
    unfold all2ListStoreCore at hrun
    cases hxy : p x y st with
    | mk b st₁ =>
      rw [hxy] at hrun; dsimp only at hrun
      obtain ⟨hInv₁, hPxy⟩ := hp x y st b st₁ hInv hxy
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        exact ⟨hInv₁, fun h => by cases h⟩
      | true =>
        simp only [↓reduceIte] at hrun
        obtain ⟨hInv', hRest⟩ := all2ListStoreCore_sound hInv₁ hp hrun
        exact ⟨hInv', fun hres => .cons (hPxy rfl) (hRest hres)⟩
  | [], _ :: _, st, st', res, hInv, _, hrun
  | _ :: _, [], st, st', res, hInv, _, hrun => by
    simp only [all2ListStoreCore, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨hInv, fun h => by cases h⟩

/-- Pairwise stateful boolean predicate on two snoc-ordered spines: checks length equality first
and compares from oldest argument (head of reversed list) to newest, preserving `Store`. -/
def all2ListStore {α : Type} (p : α → α → Store → Bool × Store)
    (xs ys : List α) (st : Store) : Bool × Store :=
  if xs.length == ys.length then all2ListStoreCore p xs.reverse ys.reverse st
  else (false, st)

theorem all2ListStore_sound {α : Type} {Inv : Store → Prop} {P : α → α → Prop}
    {p : α → α → Store → Bool × Store} {xs ys : List α} {st st' : Store} {res : Bool}
    (hInv : Inv st)
    (hp : ∀ x y st₁ b st₂, Inv st₁ → p x y st₁ = (b, st₂) → Inv st₂ ∧ (b = true → P x y))
    (hrun : all2ListStore p xs ys st = (res, st')) :
    Inv st' ∧ (res = true → List.Forall₂ P xs ys) := by
  unfold all2ListStore at hrun
  by_cases hlen : (xs.length == ys.length) = true
  · simp only [hlen, ↓reduceIte] at hrun
    obtain ⟨hInv', hRev⟩ := all2ListStoreCore_sound hInv hp hrun
    exact ⟨hInv', fun hres => List.forall₂_reverse_iff.mp (hRev hres)⟩
  · simp only [hlen] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨hInv, fun h => by cases h⟩

theorem all2ListStore_eq_true {α : Type} {Inv : Store → Prop}
    {p : α → α → Store → Bool × Store} {xs ys : List α} {st st' : Store}
    (hInv : Inv st)
    (hp : ∀ x y s₁ b s₂, Inv s₁ → p x y s₁ = (b, s₂) → Inv s₂)
    (hrun : all2ListStore p xs ys st = (true, st')) :
    Inv st' ∧ xs.length = ys.length ∧
      ∀ (i : Nat) (hi₁ : i < xs.length) (hi₂ : i < ys.length),
        ∃ s₁ s₂, Inv s₁ ∧ Inv s₂ ∧ p xs[i] ys[i] s₁ = (true, s₂) := by
  obtain ⟨hInv', hall⟩ := all2ListStore_sound
    (P := fun x y => ∃ s₁ s₂, Inv s₁ ∧ Inv s₂ ∧ p x y s₁ = (true, s₂))
    hInv (fun x y s₁ b s₂ h1 hpx => ⟨hp x y s₁ b s₂ h1 hpx,
      fun hb => ⟨s₁, s₂, h1, hp x y s₁ b s₂ h1 hpx, hb ▸ hpx⟩⟩) hrun
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp (hall rfl)
  exact ⟨hInv', hlen, fun i hi₁ hi₂ => hget i hi₁ hi₂⟩

/-- Stateful telescope argument checker threading `Store`. -/
def checkTeleStore (inferFn : KExpr → StoreM Val) (evalFn : KExpr → StoreM Val)
    (evalInFn : KExpr → VEnv → StoreM Val) (convFn : Val → Val → Store → Bool × Store)
    (ls : Array FLevel) (initVals : List Val)
    (tele args : Array KExpr) (st : Store) : Except Bool (Array Val × Store) :=
  if h : tele.size = args.size then
    let rec go (i : Nat) (vals : List Val) (acc : Array Val) (st : Store) :
        Except Bool (Array Val × Store) :=
      if hi : i < tele.size then
        let arg := args[i]'(by omega)
        match inferFn arg st with
        | .ok (tArg, st₁) =>
          match evalInFn tele[i] (VEnv.mk ls vals) st₁ with
          | .ok (tExp, st₂) =>
            let (res, st₃) := convFn tArg tExp st₂
            if res then
              match evalFn arg st₃ with
              | .ok (vArg, st₄) => go (i + 1) (vArg :: vals) (acc.push vArg) st₄
              | .error hf => .error hf
            else .error st₃.hitFuel
          | .error hf => .error hf
        | .error hf => .error hf
      else .ok (acc, st)
    termination_by tele.size - i
    go 0 initVals (Array.mkEmpty tele.size) st
  else .error false

theorem checkTeleStore_eq_some {Inv : Store → Prop}
    {inferFn evalFn : KExpr → StoreM Val}
    {evalInFn : KExpr → VEnv → StoreM Val} {convFn : Val → Val → Store → Bool × Store}
    {ls : Array FLevel} {initVals : List Val} {tele args : Array KExpr}
    {out : Array Val} {st st' : Store}
    (hInv : Inv st)
    (hinfer : ∀ e v s₁ s₂, Inv s₁ → inferFn e s₁ = .ok (v, s₂) → Inv s₂)
    (heval : ∀ e v s₁ s₂, Inv s₁ → evalFn e s₁ = .ok (v, s₂) → Inv s₂)
    (hevalIn : ∀ e ρ v s₁ s₂, Inv s₁ → evalInFn e ρ s₁ = .ok (v, s₂) → Inv s₂)
    (hconv : ∀ v₁ v₂ b s₁ s₂, Inv s₁ → convFn v₁ v₂ s₁ = (b, s₂) → Inv s₂)
    (h : checkTeleStore inferFn evalFn evalInFn convFn ls initVals tele args st = .ok (out, st')) :
    Inv st' ∧ tele.size = args.size ∧ out.size = tele.size ∧
      ∀ (i : Nat) (hi : i < tele.size) (ha : i < args.size) (ho : i < out.size),
        ∃ tArg tExp s₁ s₂ s₃ s₄ s₅,
          Inv s₁ ∧ Inv s₂ ∧ Inv s₃ ∧ Inv s₄ ∧ Inv s₅ ∧
          inferFn args[i] s₁ = .ok (tArg, s₂) ∧
          evalInFn tele[i] (VEnv.mk ls ((out.extract 0 i).toList.reverse ++ initVals)) s₂ = .ok (tExp, s₃) ∧
          convFn tArg tExp s₃ = (true, s₄) ∧
          evalFn args[i] s₄ = .ok (out[i], s₅) := by
  unfold checkTeleStore at h
  by_cases hsz : tele.size = args.size
  · simp only [hsz, ↓reduceDIte] at h
    suffices hgo : ∀ (i : Nat) (vals : List Val) (acc : Array Val) (st₁ : Store),
        i ≤ tele.size →
        acc.size = i →
        vals = acc.toList.reverse ++ initVals →
        Inv st₁ →
        checkTeleStore.go inferFn evalFn evalInFn convFn ls tele args hsz i vals acc st₁ = .ok (out, st') →
        Inv st' ∧ out.size = tele.size ∧
        (∀ (j : Nat) (hj : j < i) (ho : j < out.size) (ha : j < acc.size), out[j] = acc[j]) ∧
        (∀ (j : Nat) (hge : i ≤ j) (hj : j < tele.size) (ha : j < args.size) (ho : j < out.size),
          ∃ tArg tExp s₁ s₂ s₃ s₄ s₅,
            Inv s₁ ∧ Inv s₂ ∧ Inv s₃ ∧ Inv s₄ ∧ Inv s₅ ∧
            inferFn args[j] s₁ = .ok (tArg, s₂) ∧
            evalInFn tele[j] (VEnv.mk ls ((out.extract 0 j).toList.reverse ++ initVals)) s₂ = .ok (tExp, s₃) ∧
            convFn tArg tExp s₃ = (true, s₄) ∧
            evalFn args[j] s₄ = .ok (out[j], s₅)) by
      obtain ⟨hInv', houtSz, _, hstep⟩ :=
        hgo 0 initVals (Array.mkEmpty tele.size) st (Nat.zero_le _) (by simp) (by simp) hInv h
      exact ⟨hInv', hsz, houtSz, fun i hi ha ho => hstep i (Nat.zero_le _) hi ha ho⟩
    intro i
    induction hrem : tele.size - i generalizing i with
    | zero =>
      intro vals acc st₁ hle hacc _ hInv₁ hg
      have hieq : i = tele.size := by omega
      subst hieq
      unfold checkTeleStore.go at hg
      simp only [lt_irrefl, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      exact ⟨hInv₁, hacc, fun _ _ _ _ => rfl, fun j hge hj _ _ => by omega⟩
    | succ k ih =>
      intro vals acc st₁ hle hacc hvals hInv₁ hg
      have hilt : i < tele.size := by omega
      unfold checkTeleStore.go at hg
      simp only [hilt, ↓reduceDIte] at hg
      cases h1 : inferFn (args[i]'(by omega)) st₁ with
      | error _ => rw [h1] at hg; cases hg
      | «ok» p1 =>
        rw [h1] at hg; dsimp only at hg
        have hInv₂ := hinfer _ p1.1 st₁ p1.2 hInv₁ h1
        cases h2 : evalInFn tele[i] (VEnv.mk ls vals) p1.2 with
        | error _ => rw [h2] at hg; cases hg
        | «ok» p2 =>
          rw [h2] at hg; dsimp only at hg
          have hInv₃ := hevalIn _ _ p2.1 p1.2 p2.2 hInv₂ h2
          cases h3 : convFn p1.1 p2.1 p2.2 with
          | mk b st₃ =>
            rw [h3] at hg; dsimp only at hg
            have hInv₄ := hconv _ _ b p2.2 st₃ hInv₃ h3
            cases b with
            | false => simp at hg
            | true =>
              simp only [↓reduceIte] at hg
              cases h4 : evalFn (args[i]'(by omega)) st₃ with
              | error _ => rw [h4] at hg; cases hg
              | «ok» p4 =>
                rw [h4] at hg; dsimp only at hg
                have hInv₅ := heval _ p4.1 st₃ p4.2 hInv₄ h4
                have hvals' : p4.1 :: vals = (acc.push p4.1).toList.reverse ++ initVals := by
                  rw [hvals]; simp
                obtain ⟨hInv', houtSz, hpref, hstep⟩ :=
                  ih (i + 1) (by omega) (p4.1 :: vals) (acc.push p4.1) p4.2
                    (by omega) (by simp [hacc]) hvals' hInv₅ hg
                refine ⟨hInv', houtSz, ?_, ?_⟩
                · intro j hj ho ha
                  have h1' := hpref j (by omega) ho (by simp [hacc]; omega)
                  rw [Array.getElem_push_lt (by omega)] at h1'
                  exact h1'
                · intro j hge hj ha ho
                  by_cases hjeq : j = i
                  · subst hjeq
                    have houti : out[j] = p4.1 := by
                      have h1' := hpref j (Nat.lt_succ_self j) ho (by simp [hacc])
                      have h2' : (acc.push p4.1)[j]'(by simp [hacc]) = p4.1 := by
                        simpa [hacc] using Array.getElem_push_eq (xs := acc) (x := p4.1)
                      exact h1'.trans h2'
                    have hextr : out.extract 0 j = acc := by
                      apply Array.ext
                      · simp [houtSz, hacc]; omega
                      · intro m hm₁ hm₂
                        rw [Array.getElem_extract]
                        have hmj : m < j := by omega
                        have h1' := hpref m (by omega) (by omega) (by simp [hacc]; omega)
                        simpa [Array.getElem_push_lt (by omega)] using h1'
                    rw [hextr, ← hvals, houti]
                    exact ⟨p1.1, p2.1, st₁, p1.2, p2.2, st₃, p4.2,
                      hInv₁, hInv₂, hInv₃, hInv₄, hInv₅, h1, h2, h3, h4⟩
                  · exact hstep j (by omega) hj ha ho
  · simp only [hsz, ↓reduceDIte] at h; cases h

/-! ### Semantic operation postconditions and `StoreInv` -/

/-- Postcondition of `evalM`: every denoted input in a represented environment produces a
representative equal to the substituted expression at every supplied typing. -/
def EvalPost {ζ : Sigs} (E : Env ζ) (ℓ : Nat) (e : KExpr) (ρ : VEnv) (v : Val) : Prop :=
  ∀ {n ℓ₀ k : Nat} {Γ : Ctx ζ ℓ 0 n} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n}
    {e' : Expr ζ ℓ₀ k},
    E[Γ] ⊢ ok → KExpr.Denotes E ℓ₀ k e e' → EnvRep E Γ ρ ls σ →
    ∃ r : Expr ζ ℓ n, Val.Rep E Γ v r ∧
      ∀ T, E[Γ] ⊢ (e'{fun j => (⟦ls j⟧ : Level ℓ)}).subst σ : T →
        E[Γ] ⊢ (e'{fun j => (⟦ls j⟧ : Level ℓ)}).subst σ ≡ r : T

/-- Postcondition of `whnfM`: every represented, typable input reduces to a representative
equal to it at every supplied typing. -/
def WhnfPost {ζ : Sigs} (E : Env ζ) (ℓ : Nat) (vctx : VCtx) (v w : Val) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e : Expr ζ ℓ n},
    E[Γ] ⊢ ok → VCtxRep E Γ vctx → Val.Rep E Γ v e → (∃ T, E[Γ] ⊢ e : T) →
    ∃ r : Expr ζ ℓ n, Val.Rep E Γ w r ∧
      ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T

/-- Postcondition of `inferValM`: conditional infer-only on a represented typed value. -/
def InferValPost {ζ : Sigs} (E : Env ζ) (ℓ : Nat) (vctx : VCtx) (v vt : Val) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e T : Expr ζ ℓ n},
    E[Γ] ⊢ ok → VCtxRep E Γ vctx → Val.Rep E Γ v e → E[Γ] ⊢ e : T →
    ∃ T' : Expr ζ ℓ n, Val.Rep E Γ vt T' ∧ E[Γ] ⊢ e : T'

/-- Postcondition of `inferOnlyM`: conditional infer-only on a denoted typed expression. -/
def InferOnlyPost {ζ : Sigs} (E : Env ζ) (ℓ : Nat) (vctx : VCtx) (e : KExpr) (ρ : VEnv) (vt : Val) : Prop :=
  ∀ {n ℓ₀ k : Nat} {Γ : Ctx ζ ℓ 0 n} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n}
    {e' : Expr ζ ℓ₀ k} {T : Expr ζ ℓ n},
    E[Γ] ⊢ ok → VCtxRep E Γ vctx → KExpr.Denotes E ℓ₀ k e e' → EnvRep E Γ ρ ls σ →
    E[Γ] ⊢ (e'{fun j => (⟦ls j⟧ : Level ℓ)}).subst σ : T →
    ∃ T' : Expr ζ ℓ n, Val.Rep E Γ vt T' ∧ E[Γ] ⊢ (e'{fun j => (⟦ls j⟧ : Level ℓ)}).subst σ : T'

/-- Postcondition of `inferM`: full inference certifying denotation and typing of raw `KExpr`
at the current universe scope (`ℓ₀ = ℓ`, `ls = param`) with a variable-surjective substitution. -/
def InferPost {ζ : Sigs} (E : Env ζ) (ℓ : Nat) (vctx : VCtx) (e : KExpr) (ρ : VEnv) (vt : Val) : Prop :=
  ∀ {n ℓ₀ k : Nat} {Γ : Ctx ζ ℓ 0 n} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n},
    E[Γ] ⊢ ok → VCtxRep E Γ vctx → EnvRep E Γ ρ ls σ → EnvTyped E Γ σ →
    (hℓ : ℓ₀ = ℓ) → (∀ j : Fin ℓ₀, (⟦ls j⟧ : Level ℓ) = Level.param (j.cast hℓ)) →
    (∃ τ : Ren n k, ∀ j : Var n, σ (τ j) = .var j) →
    ∃ (e' : Expr ζ ℓ₀ k) (T' : Expr ζ ℓ n),
      KExpr.Denotes E ℓ₀ k e e' ∧ Val.Rep E Γ vt T' ∧
      E[Γ] ⊢ (e'{fun j => (⟦ls j⟧ : Level ℓ)}).subst σ : T'

/-- Postcondition of `convM` (strong `DefEqSpec`): separately typed representatives are equal at `T₁`. -/
def ConvPost {ζ : Sigs} (E : Env ζ) (ℓ : Nat) (vctx : VCtx) (v₁ v₂ : Val) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ T₁ T₂ : Expr ζ ℓ n},
    E[Γ] ⊢ ok → VCtxRep E Γ vctx → Val.Rep E Γ v₁ e₁ → Val.Rep E Γ v₂ e₂ →
    E[Γ] ⊢ e₁ : T₁ → E[Γ] ⊢ e₂ : T₂ → E[Γ] ⊢ e₁ ≡ e₂ : T₁

theorem ConvPost.symm {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {vctx : VCtx} {v₁ v₂ : Val}
    (hE : EnvWF E) (h : ConvPost E ℓ vctx v₁ v₂) : ConvPost E ℓ vctx v₂ v₁ := by
  intro n Γ e₂ e₁ T₂ T₁ hΓ hctx hr₂ hr₁ ht₂ ht₁
  exact Defeq.retype hE hΓ (h hΓ hctx hr₁ hr₂ ht₁ ht₂).symm ht₂

/-- Semantic store invariant: every cached entry in all six maps satisfies its operation postcondition. -/
def StoreInv {ζ : Sigs} (E : Env ζ) (ℓ : Nat) (st : Store) : Prop :=
  (∀ (e : KExpr) (ρ : VEnv) (v : Val), st.evalCache[(e, ρ)]? = some v → EvalPost E ℓ e ρ v) ∧
  (∀ (ud : Bool) (c : VCtx) (v w : Val), st.whnfCache[(ud, c, v)]? = some w → WhnfPost E ℓ c v w) ∧
  (∀ (c : VCtx) (v vt : Val), st.inferValCache[(c, v)]? = some vt → InferValPost E ℓ c v vt) ∧
  (∀ (c : VCtx) (e : KExpr) (ρ : VEnv) (vt : Val), st.inferOnlyCache[(c, e, ρ)]? = some vt → InferOnlyPost E ℓ c e ρ vt) ∧
  (∀ (c : VCtx) (e : KExpr) (ρ : VEnv) (vt : Val), st.inferCache[(c, e, ρ)]? = some vt → InferPost E ℓ c e ρ vt) ∧
  (∀ (c : VCtx) (v₁ v₂ : Val), st.equalCache[(c, v₁, v₂)]? = some () → ConvPost E ℓ c v₁ v₂)

theorem StoreInv.empty {ζ : Sigs} (E : Env ζ) (ℓ : Nat) : StoreInv E ℓ Store.empty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ h; simp [Store.empty] at h
  · intro _ _ _ _ h; simp [Store.empty] at h
  · intro _ _ _ h; simp [Store.empty] at h
  · intro _ _ _ _ h; simp [Store.empty] at h
  · intro _ _ _ _ h; simp [Store.empty] at h
  · intro _ _ _ h; simp [Store.empty] at h

private theorem hashMap_insert_inv {K V : Type} [BEq K] [Hashable K] [LawfulBEq K]
    {P : K → V → Prop} {m : Std.HashMap K V} {k : K} {v : V}
    (hm : ∀ k' v', m[k']? = some v' → P k' v') (hkv : P k v) :
    ∀ k' v', (m.insert k v)[k']? = some v' → P k' v' := by
  intro k' v' h
  rw [Std.HashMap.getElem?_insert] at h
  by_cases heq : (k == k') = true
  · simp only [heq, ↓reduceIte, Option.some.injEq] at h
    cases eq_of_beq heq; cases h; exact hkv
  · simp only [heq] at h; exact hm k' v' h

theorem StoreInv.insertEval {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {st : Store}
    {e : KExpr} {ρ : VEnv} {v : Val}
    (hst : StoreInv E ℓ st) (hpost : EvalPost E ℓ e ρ v) :
    StoreInv E ℓ { st with evalCache := st.evalCache.insert (e, ρ) v } :=
  ⟨fun e' ρ' v' => hashMap_insert_inv (P := fun k v => EvalPost E ℓ k.1 k.2 v) (fun k => hst.1 k.1 k.2) hpost (e', ρ') v',
    hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩

theorem StoreInv.insertWhnf {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {st : Store}
    {ud : Bool} {c : VCtx} {v w : Val}
    (hst : StoreInv E ℓ st) (hpost : WhnfPost E ℓ c v w) :
    StoreInv E ℓ { st with whnfCache := st.whnfCache.insert (ud, c, v) w } :=
  ⟨hst.1, fun ud' c' v' w' => hashMap_insert_inv (P := fun k w => WhnfPost E ℓ k.2.1 k.2.2 w) (fun k => hst.2.1 k.1 k.2.1 k.2.2) hpost (ud', c', v') w',
    hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩

theorem StoreInv.insertInferVal {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {st : Store}
    {c : VCtx} {v vt : Val}
    (hst : StoreInv E ℓ st) (hpost : InferValPost E ℓ c v vt) :
    StoreInv E ℓ { st with inferValCache := st.inferValCache.insert (c, v) vt } :=
  ⟨hst.1, hst.2.1, fun c' v' vt' => hashMap_insert_inv (P := fun k vt => InferValPost E ℓ k.1 k.2 vt) (fun k => hst.2.2.1 k.1 k.2) hpost (c', v') vt',
    hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩

theorem StoreInv.insertInferOnly {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {st : Store}
    {c : VCtx} {e : KExpr} {ρ : VEnv} {vt : Val}
    (hst : StoreInv E ℓ st) (hpost : InferOnlyPost E ℓ c e ρ vt) :
    StoreInv E ℓ { st with inferOnlyCache := st.inferOnlyCache.insert (c, e, ρ) vt } :=
  ⟨hst.1, hst.2.1, hst.2.2.1,
    fun c' e' ρ' vt' => hashMap_insert_inv (P := fun k vt => InferOnlyPost E ℓ k.1 k.2.1 k.2.2 vt) (fun k => hst.2.2.2.1 k.1 k.2.1 k.2.2) hpost (c', e', ρ') vt',
    hst.2.2.2.2.1, hst.2.2.2.2.2⟩

theorem StoreInv.insertInfer {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {st : Store}
    {c : VCtx} {e : KExpr} {ρ : VEnv} {vt : Val}
    (hst : StoreInv E ℓ st) (hpost : InferPost E ℓ c e ρ vt) :
    StoreInv E ℓ { st with inferCache := st.inferCache.insert (c, e, ρ) vt } :=
  ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1,
    fun c' e' ρ' vt' => hashMap_insert_inv (P := fun k vt => InferPost E ℓ k.1 k.2.1 k.2.2 vt) (fun k => hst.2.2.2.2.1 k.1 k.2.1 k.2.2) hpost (c', e', ρ') vt',
    hst.2.2.2.2.2⟩

theorem StoreInv.insertEqual {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {st : Store}
    {c : VCtx} {v₁ v₂ : Val}
    (hst : StoreInv E ℓ st) (hpost : ConvPost E ℓ c v₁ v₂) :
    StoreInv E ℓ { st with equalCache := st.equalCache.insert (c, v₁, v₂) () } :=
  ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1,
    fun c' v₁' v₂' => hashMap_insert_inv (P := fun k _ => ConvPost E ℓ k.1 k.2.1 k.2.2) (fun k _ => hst.2.2.2.2.2 k.1 k.2.1 k.2.2) hpost (c', v₁', v₂') ()⟩

/-! ### Generic cache wrappers for `StoreM` and `convM` -/

/-- Generic exact-key memoisation wrapper for `StoreM` operations. -/
def withCache {K V : Type} [BEq K] [Hashable K]
    (cond : Bool) (get : Store → Std.HashMap K V)
    (put : Store → Std.HashMap K V → Store)
    (key : K) (run : StoreM V) (st : Store) : Except Bool (V × Store) :=
  if cond then
    match (get st)[key]? with
    | some v => .ok (v, st)
    | none =>
      match run st with
      | .ok (v, st') =>
        if st'.hitFuel then .ok (v, st')
        else .ok (v, put st' ((get st').insert key v))
      | .error hf => .error hf
  else run st

theorem withCache_sound {K V : Type} [BEq K] [Hashable K]
    {Inv : Store → Prop} {Post : V → Prop}
    {cond : Bool} {get : Store → Std.HashMap K V} {put : Store → Std.HashMap K V → Store}
    {key : K} {run : StoreM V} {st st' : Store} {v : V}
    (hInv : Inv st)
    (hhit : ∀ s v₀, Inv s → (get s)[key]? = some v₀ → Post v₀)
    (hins : ∀ s v₀, Inv s → Post v₀ → Inv (put s ((get s).insert key v₀)))
    (hrunInv : ∀ v₀ s s', Inv s → run s = .ok (v₀, s') → Inv s')
    (hrunPost : ∀ v₀ s', run st = .ok (v₀, s') → Post v₀)
    (h : withCache cond get put key run st = .ok (v, st')) :
    Post v ∧ Inv st' := by
  unfold withCache at h
  cases cond with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨hrunPost v st' h, hrunInv v st st' hInv h⟩
  | true =>
    simp only [↓reduceIte] at h
    cases hlu : (get st)[key]? with
    | some v₀ =>
      rw [hlu] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hhit st v₀ hInv hlu, hInv⟩
    | none =>
      rw [hlu] at h
      cases hr : run st with
      | error _ => rw [hr] at h; cases h
      | «ok» p =>
        rw [hr] at h
        by_cases hhf : p.2.hitFuel = true
        · simp only [hhf, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hrunPost p.1 p.2 hr, hrunInv p.1 st p.2 hInv hr⟩
        · simp only [hhf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hrunPost p.1 p.2 hr, hins p.2 p.1 (hrunInv p.1 st p.2 hInv hr) (hrunPost p.1 p.2 hr)⟩

/-- Decrement an active speculative probe budget by one conversion step. -/
def nextProbeBudget : Option Nat → Option Nat
  | some (n + 1) => some n
  | _ => none

/-- Equality-cache wrapper for `convM`: structural reflexivity, symmetric `equalCache` hit
(including at opened lambda body roots), symmetric `unequalCache` hit, speculative probe budget
check, positive caching on `true`, and negative caching on `false` only when no sub-call hit
fuel/budget exhaustion (`!st'.hitFuel`). -/
def withConvCache (vctx : VCtx) (v₁ v₂ : Val) (run : Store → Bool × Store) (st : Store) :
    Bool × Store :=
  if v₁ == v₂ then (true, st)
  else if (st.equalCache[(vctx, v₁, v₂)]?).isSome then (true, st)
  else if (st.equalCache[(vctx, v₂, v₁)]?).isSome then (true, st)
  else if (st.unequalCache[(vctx, v₁, v₂)]?).isSome then (false, st)
  else if (st.unequalCache[(vctx, v₂, v₁)]?).isSome then (false, st)
  else
    match st.probeLeft with
    | some 0 => (false, { st with hitFuel := true })
    | p =>
      let prevHit := st.hitFuel
      let (res, st') := run { st with hitFuel := false, probeLeft := nextProbeBudget p }
      let st'' := { st' with hitFuel := prevHit || st'.hitFuel }
      if res then
        (true, { st'' with equalCache := st''.equalCache.insert (vctx, v₁, v₂) () })
      else if !st'.hitFuel then
        (false, { st'' with unequalCache := st''.unequalCache.insert (vctx, v₁, v₂) () })
      else (false, st'')

theorem withConvCache_sound {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {vctx : VCtx}
    {v₁ v₂ : Val} {run : Store → Bool × Store} {res : Bool} {st st' : Store}
    (hE : EnvWF E) (hInv : StoreInv E ℓ st)
    (hrefl : v₁ = v₂ → ConvPost E ℓ vctx v₁ v₂)
    (hrunInv : ∀ b s s', StoreInv E ℓ s → run s = (b, s') → StoreInv E ℓ s')
    (hrunPost : ∀ s s', StoreInv E ℓ s → run s = (true, s') → ConvPost E ℓ vctx v₁ v₂)
    (h : withConvCache vctx v₁ v₂ run st = (res, st')) :
    StoreInv E ℓ st' ∧ (res = true → ConvPost E ℓ vctx v₁ v₂) := by
  unfold withConvCache at h
  dsimp only at h
  by_cases hbeq : (v₁ == v₂) = true
  · simp only [hbeq, ↓reduceIte, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hInv, fun _ => hrefl (eq_of_beq hbeq)⟩
  · simp only [hbeq] at h
    by_cases hhit1 : (st.equalCache[(vctx, v₁, v₂)]?).isSome = true
    · simp only [hhit1, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      cases hget : st.equalCache[(vctx, v₁, v₂)]? with
      | none => rw [hget] at hhit1; simp at hhit1
      | some u =>
        cases u
        exact ⟨hInv, fun _ => hInv.2.2.2.2.2 vctx v₁ v₂ hget⟩
    · simp only [hhit1] at h
      by_cases hhit2 : (st.equalCache[(vctx, v₂, v₁)]?).isSome = true
      · simp only [hhit2, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        cases hget : st.equalCache[(vctx, v₂, v₁)]? with
        | none => rw [hget] at hhit2; simp at hhit2
        | some u =>
          cases u
          exact ⟨hInv, fun _ => ConvPost.symm hE (hInv.2.2.2.2.2 vctx v₂ v₁ hget)⟩
      · simp only [hhit2] at h
        by_cases hneg1 : (st.unequalCache[(vctx, v₁, v₂)]?).isSome = true
        · simp only [hneg1, ↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨hInv, fun hf => by cases hf⟩
        · simp only [hneg1] at h
          by_cases hneg2 : (st.unequalCache[(vctx, v₂, v₁)]?).isSome = true
          · simp only [hneg2, ↓reduceIte] at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            exact ⟨hInv, fun hf => by cases hf⟩
          · simp only [hneg2] at h
            have hstep : ∀ p,
                (let prevHit := st.hitFuel
                 let (res0, s') := run { st with hitFuel := false, probeLeft := nextProbeBudget p }
                 let st'' := { s' with hitFuel := prevHit || s'.hitFuel }
                 if res0 = true then
                   (true, { st'' with equalCache := st''.equalCache.insert (vctx, v₁, v₂) () })
                 else if !s'.hitFuel = true then
                   (false, { st'' with unequalCache := st''.unequalCache.insert (vctx, v₁, v₂) () })
                 else (false, st'')) = (res, st') →
                StoreInv E ℓ st' ∧ (res = true → ConvPost E ℓ vctx v₁ v₂) := by
              intro p hrun
              cases hr : run { st with hitFuel := false, probeLeft := nextProbeBudget p } with
              | mk b s' =>
                rw [hr] at hrun; dsimp only at hrun
                have hs' := hrunInv b { st with hitFuel := false, probeLeft := nextProbeBudget p } s' hInv hr
                cases b with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hrun
                  cases hhf : s'.hitFuel with
                  | false =>
                    simp only [hhf] at hrun
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrun
                    exact ⟨hs', fun hf => by cases hf⟩
                  | true =>
                    simp only [hhf] at hrun
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrun
                    exact ⟨hs', fun hf => by cases hf⟩
                | true =>
                  simp only [↓reduceIte] at hrun
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrun
                  have hpost : ConvPost E ℓ vctx v₁ v₂ :=
                    hrunPost { st with hitFuel := false, probeLeft := nextProbeBudget p } s' hInv hr
                  exact ⟨hs'.insertEqual hpost, fun _ => hpost⟩
            cases hp : st.probeLeft with
            | none => rw [hp] at h; exact hstep none h
            | some n =>
              cases n with
              | zero =>
                rw [hp] at h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                exact ⟨hInv, fun hf => by cases hf⟩
              | succ m =>
                rw [hp] at h; exact hstep (some (m + 1)) h

/-! ### Compositional store-invariant preservation (`StorePres`, `ConvPres`) -/

/-- A `StoreM α` program preserves `Inv`. -/
structure StorePres (Inv : Store → Prop) {α : Type} (m : StoreM α) : Prop where
  pres : ∀ a st st', Inv st → m st = .ok (a, st') → Inv st'

/-- A `Store → Bool × Store` program preserves `Inv`. -/
structure ConvPres (Inv : Store → Prop) (c : Store → Bool × Store) : Prop where
  pres : ∀ b st st', Inv st → c st = (b, st') → Inv st'

theorem StorePres.pure_val {Inv : Store → Prop} {α : Type} (a : α) :
    StorePres Inv (fun st => .ok (a, st)) :=
  ⟨fun _ _ _ hi h => by cases h; exact hi⟩

theorem StorePres.pure {Inv : Store → Prop} {α : Type} (a : α) :
    StorePres Inv (Pure.pure a : StoreM α) :=
  StorePres.pure_val a

theorem StorePres.fail {Inv : Store → Prop} {α : Type} :
    StorePres Inv (StoreM.fail : StoreM α) :=
  ⟨fun _ _ _ _ h => by cases h⟩

theorem StorePres.exhausted {Inv : Store → Prop} {α : Type} :
    StorePres Inv (StoreM.exhausted : StoreM α) :=
  ⟨fun _ _ _ _ h => by cases h⟩

theorem StorePres.error {Inv : Store → Prop} {α : Type} (hf : Bool) :
    StorePres Inv (fun _ => (Except.error hf : Except Bool (α × Store))) :=
  ⟨fun _ _ _ _ h => by cases h⟩

theorem StorePres.guard {Inv : Store → Prop} (b : Bool) :
    StorePres Inv (StoreM.guard b) :=
  ⟨fun _ _ _ hi h => by unfold StoreM.guard at h; split at h <;> cases h; exact hi⟩

theorem StorePres.guardOpt {Inv : Store → Prop} (o : Option Bool) :
    StorePres Inv (StoreM.guardOpt o) :=
  ⟨fun _ _ _ hi h => by unfold StoreM.guardOpt at h; cases o with | none => cases h | some b => cases b <;> cases h; exact hi⟩

theorem StorePres.ofOption {Inv : Store → Prop} {α : Type} (o : Option α) :
    StorePres Inv (StoreM.ofOption o) :=
  ⟨fun _ _ _ hi h => by unfold StoreM.ofOption at h; cases o <;> cases h; exact hi⟩

theorem StorePres.bind {Inv : Store → Prop} {α β : Type} {x : StoreM α} {f : α → StoreM β}
    (hx : StorePres Inv x) (hf : ∀ a, StorePres Inv (f a)) :
    StorePres Inv (x >>= f) :=
  ⟨fun b st st' hi h => by
    obtain ⟨a, s₁, h1, h2⟩ := storeM_bind_eq_some h
    exact (hf a).pres b s₁ st' (hx.pres a st s₁ hi h1) h2⟩

theorem StorePres.guardConv {Inv : Store → Prop} {c : Store → Bool × Store}
    (hc : ConvPres Inv c) : StorePres Inv (StoreM.guardConv c) :=
  ⟨fun _ st st' hi h => by
    unfold StoreM.guardConv at h
    cases h1 : c st with | mk b s₁ =>
      rw [h1] at h; dsimp only at h
      cases b <;> simp at h
      exact h ▸ hc.pres true st s₁ hi h1⟩

theorem StorePres.mapMStore {Inv : Store → Prop} {α β : Type} {f : α → StoreM β} {xs : Array α}
    (hf : ∀ x, StorePres Inv (f x)) : StorePres Inv (mapMStore f xs) :=
  ⟨fun _ _ _ hi h =>
    (mapMStore_sound (P := fun _ _ => True) hi (fun x b s₁ s₂ hs hm => ⟨trivial, (hf x).pres b s₁ s₂ hs hm⟩) h).2.2⟩

theorem StorePres.foldlMStore {Inv : Store → Prop} {α β : Type} {f : α → β → StoreM α}
    {init : α} {xs : Array β}
    (hf : ∀ acc x, StorePres Inv (f acc x)) : StorePres Inv (foldlMStore f init xs) :=
  ⟨fun _ _ _ hi h =>
    (foldlMStore_eq_some hi (fun acc x acc' s₁ s₂ hs hm => (hf acc x).pres acc' s₁ s₂ hs hm) h).1⟩

theorem StorePres.foldrSpineMStore {Inv : Store → Prop} {α β : Type} {f : α → β → StoreM α}
    {init : α} {sp : List β}
    (hf : ∀ acc x, StorePres Inv (f acc x)) : StorePres Inv (foldrSpineMStore f init sp) :=
  ⟨fun _ _ _ hi h =>
    foldrSpineMStore_inv hi (fun acc x acc' s₁ s₂ hs hm => (hf acc x).pres acc' s₁ s₂ hs hm) h⟩

theorem StorePres.checkTeleStore {Inv : Store → Prop}
    {inf ev : KExpr → StoreM Val} {evIn : KExpr → VEnv → StoreM Val}
    {cv : Val → Val → Store → Bool × Store} {ls : Array FLevel} {iv : List Val}
    {tele args : Array KExpr}
    (hinf : ∀ e, StorePres Inv (inf e)) (hev : ∀ e, StorePres Inv (ev e))
    (hevIn : ∀ e ρ, StorePres Inv (evIn e ρ)) (hcv : ∀ a b, ConvPres Inv (cv a b)) :
    StorePres Inv (checkTeleStore inf ev evIn cv ls iv tele args) :=
  ⟨fun _ _ _ hi h =>
    (checkTeleStore_eq_some hi
      (fun e v s₁ s₂ hs hm => (hinf e).pres v s₁ s₂ hs hm)
      (fun e v s₁ s₂ hs hm => (hev e).pres v s₁ s₂ hs hm)
      (fun e ρ v s₁ s₂ hs hm => (hevIn e ρ).pres v s₁ s₂ hs hm)
      (fun a b r s₁ s₂ hs hm => (hcv a b).pres r s₁ s₂ hs hm) h).1⟩

theorem StorePres.matchStore {Inv : Store → Prop} {α β : Type}
    {m : StoreM α} {f : α → StoreM β} {g : Bool → StoreM β}
    (hm : StorePres Inv m) (hf : ∀ a, StorePres Inv (f a)) (hg : ∀ e, StorePres Inv (g e)) :
    StorePres Inv (fun st => match m st with | .ok (a, s₁) => f a s₁ | .error e => g e st) :=
  ⟨fun b st st' hi h => by
    cases h1 : m st with
    | error e => rw [h1] at h; exact (hg e).pres b st st' hi h
    | «ok» p => rw [h1] at h; exact (hf p.1).pres b p.2 st' (hm.pres p.1 st p.2 hi h1) h⟩

theorem StorePres.matchStoreNone {Inv : Store → Prop} {α β : Type}
    {m : StoreM α} {f : α → StoreM β} {g : Bool → StoreM β}
    (hm : StorePres Inv m) (hf : ∀ a, StorePres Inv (f a)) (hg : ∀ e, StorePres Inv (g e)) :
    StorePres Inv (fun st => match m st with | .error e => g e st | .ok (a, s₁) => f a s₁) :=
  ⟨fun b st st' hi h => by
    cases h1 : m st with
    | error e => rw [h1] at h; exact (hg e).pres b st st' hi h
    | «ok» p => rw [h1] at h; exact (hf p.1).pres b p.2 st' (hm.pres p.1 st p.2 hi h1) h⟩

theorem StorePres.matchConv {Inv : Store → Prop} {α : Type}
    {c : Store → Bool × Store} {f g : StoreM α}
    (hc : ConvPres Inv c) (hf : StorePres Inv f) (hg : StorePres Inv g) :
    StorePres Inv (fun st => let (b, s₁) := c st; if b then f s₁ else g s₁) :=
  ⟨fun a st st' hi h => by
    cases h1 : c st with | mk b s₁ =>
      rw [h1] at h; dsimp only at h
      have hs₁ := hc.pres b st s₁ hi h1
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
      · exact hg.pres a s₁ st' hs₁ h
      · exact hf.pres a s₁ st' hs₁ h⟩

theorem StorePres.matchStorePure {Inv : Store → Prop} {α β : Type} (b : β)
    {m : StoreM α} {f : α → StoreM β}
    (hm : StorePres Inv m) (hf : ∀ a, StorePres Inv (f a)) :
    StorePres Inv (fun st => match m st with | .ok (a, s₁) => f a s₁ | .error _ => .ok (b, st)) :=
  StorePres.matchStore hm hf (fun _ => StorePres.pure_val b)

theorem StorePres.matchConvProj {Inv : Store → Prop} {α : Type}
    {c : Store → Bool × Store} {f g : StoreM α}
    (hc : ConvPres Inv c) (hf : StorePres Inv f) (hg : StorePres Inv g) :
    StorePres Inv (fun st => if (c st).1 = true then f (c st).2 else g (c st).2) :=
  StorePres.matchConv hc hf hg

theorem StorePres.matchConvProjPure {Inv : Store → Prop} {α : Type} (a : α)
    {c : Store → Bool × Store} {f : StoreM α}
    (hc : ConvPres Inv c) (hf : StorePres Inv f) :
    StorePres Inv (fun st => if (c st).1 = true then f (c st).2 else .ok (a, (c st).2)) :=
  StorePres.matchConv hc hf (StorePres.pure_val a)

theorem ConvPres.pure {Inv : Store → Prop} (b : Bool) :
    ConvPres Inv (fun st => (b, st)) :=
  ⟨fun _ _ _ hi h => by cases h; exact hi⟩

theorem ConvPres.pure_hitFuel {ζ : Sigs} {E : Env ζ} {ℓ : Nat} (b hf : Bool) :
    ConvPres (StoreInv E ℓ) (fun st => (b, { st with hitFuel := st.hitFuel || hf })) :=
  ⟨fun _ _ _ hi h => by cases h; exact hi⟩

theorem ConvPres.pure_hitFuel_true {ζ : Sigs} {E : Env ζ} {ℓ : Nat} (b : Bool) :
    ConvPres (StoreInv E ℓ) (fun st => (b, { st with hitFuel := true })) :=
  ⟨fun _ _ _ hi h => by cases h; exact hi⟩

theorem ConvPres.all2ArrStore {Inv : Store → Prop} {α : Type}
    {p : α → α → Store → Bool × Store} {xs ys : Array α}
    (hp : ∀ x y, ConvPres Inv (p x y)) : ConvPres Inv (all2ArrStore p xs ys) :=
  ⟨fun _ _ _ hi h =>
    (all2ArrStore_sound (P := fun _ _ => True) hi
      (fun x y s₁ r s₂ hs hm => ⟨(hp x y).pres r s₁ s₂ hs hm, fun _ => trivial⟩) h).1⟩

theorem ConvPres.all2ListStore {Inv : Store → Prop} {α : Type}
    {p : α → α → Store → Bool × Store} {xs ys : List α}
    (hp : ∀ x y, ConvPres Inv (p x y)) : ConvPres Inv (all2ListStore p xs ys) :=
  ⟨fun _ _ _ hi h =>
    (all2ListStore_sound (P := fun _ _ => True) hi
      (fun x y s₁ r s₂ hs hm => ⟨(hp x y).pres r s₁ s₂ hs hm, fun _ => trivial⟩) h).1⟩

theorem ConvPres.matchStore {Inv : Store → Prop} {α : Type}
    {m : StoreM α} {f : α → Store → Bool × Store} {g : Bool → Store → Bool × Store}
    (hm : StorePres Inv m) (hf : ∀ a, ConvPres Inv (f a)) (hg : ∀ e, ConvPres Inv (g e)) :
    ConvPres Inv (fun st => match m st with | .ok (a, s₁) => f a s₁ | .error e => g e st) :=
  ⟨fun b st st' hi h => by
    cases h1 : m st with
    | error e => rw [h1] at h; exact (hg e).pres b st st' hi h
    | «ok» p => rw [h1] at h; exact (hf p.1).pres b p.2 st' (hm.pres p.1 st p.2 hi h1) h⟩

theorem ConvPres.matchStoreNone {Inv : Store → Prop} {α : Type}
    {m : StoreM α} {f : α → Store → Bool × Store} {g : Bool → Store → Bool × Store}
    (hm : StorePres Inv m) (hf : ∀ a, ConvPres Inv (f a)) (hg : ∀ e, ConvPres Inv (g e)) :
    ConvPres Inv (fun st => match m st with | .error e => g e st | .ok (a, s₁) => f a s₁) :=
  ⟨fun b st st' hi h => by
    cases h1 : m st with
    | error e => rw [h1] at h; exact (hg e).pres b st st' hi h
    | «ok» p => rw [h1] at h; exact (hf p.1).pres b p.2 st' (hm.pres p.1 st p.2 hi h1) h⟩

theorem ConvPres.matchConv {Inv : Store → Prop}
    {c : Store → Bool × Store} {f g : Store → Bool × Store}
    (hc : ConvPres Inv c) (hf : ConvPres Inv f) (hg : ConvPres Inv g) :
    ConvPres Inv (fun st => let (b, s₁) := c st; if b then f s₁ else g s₁) :=
  ⟨fun res st st' hi h => by
    cases h1 : c st with | mk b s₁ =>
      rw [h1] at h; dsimp only at h
      have hs₁ := hc.pres b st s₁ hi h1
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
      · exact hg.pres res s₁ st' hs₁ h
      · exact hf.pres res s₁ st' hs₁ h⟩

theorem ConvPres.matchConvProj {Inv : Store → Prop}
    {c : Store → Bool × Store} {f g : Store → Bool × Store}
    (hc : ConvPres Inv c) (hf : ConvPres Inv f) (hg : ConvPres Inv g) :
    ConvPres Inv (fun st => if (c st).1 = true then f (c st).2 else g (c st).2) :=
  ConvPres.matchConv hc hf hg

theorem ConvPres.matchConvProjFalse {Inv : Store → Prop}
    {c : Store → Bool × Store} {f : Store → Bool × Store}
    (hc : ConvPres Inv c) (hf : ConvPres Inv f) :
    ConvPres Inv (fun st => if (c st).1 = true then f (c st).2 else (false, (c st).2)) :=
  ConvPres.matchConv hc hf (ConvPres.pure false)

theorem StorePres.ite {Inv : Store → Prop} {c : Prop} [Decidable c] {α : Type}
    {f g : StoreM α} (hf : StorePres Inv f) (hg : StorePres Inv g) :
    StorePres Inv (fun st => if c then f st else g st) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact hf
  · exact hg

theorem ConvPres.ite {Inv : Store → Prop} {c : Prop} [Decidable c]
    {f g : Store → Bool × Store} (hf : ConvPres Inv f) (hg : ConvPres Inv g) :
    ConvPres Inv (fun st => if c then f st else g st) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact hf
  · exact hg

end Metalean.Checker.Value
