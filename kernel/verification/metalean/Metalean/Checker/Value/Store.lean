/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.Helpers
import Std.Data.HashMap.Lemmas

/-!
# Memoised Store, Hashable/LawfulBEq Keys, and Strengthened Environment Invariant (Stage 3)

Provides:
1. `LawfulBEq`, `Hashable`, and `LawfulHashable` for `KExpr`, `VEnv`, `VHead`, and `Val`.
2. `EnvTypedAt`: strengthened substitution typing against a caller's source telescope `Δ` and
   per-slot let definitions `defs` (extending `EnvTyped` with telescope and let-equation witnesses).
3. `Store`: exact-key `Std.HashMap` caches for `eval`, `whnf`, `inferVal`, `inferOnly`, `infer`,
   and strong `equal` (enabling root equality-cache hits at opened lambda bodies = removable check #4).
4. `StoreM` monadic combinators (`mapMStore`, `foldlMStore`, `foldrSpineMStore`, `all2ArrStore`,
   `all2ListStore`, `checkTeleStore`) and their invariant-preserving soundness lemmas.
5. `StoreInv` and its empty/lookup/insertion lemmas.
-/

@[expose] public section

namespace Metalean.Checker.Value

open Metalean.Checker.Fast (FLevel)

/-! ### `LawfulBEq`, `Hashable`, and `LawfulHashable` for `KExpr`, `VEnv`, `VHead`, `Val` -/

mutual
theorem KExpr.beq_refl : ∀ (e : KExpr), KExpr.beq e e = true
  | .bvar _ => by simp [KExpr.beq]
  | .sort _ => by simp [KExpr.beq]
  | .const _ _ => by simp [KExpr.beq]
  | .ind _ _ _ ps is => by
    simp [KExpr.beq, KExpr.beqArr_refl ps, KExpr.beqArr_refl is]
  | .ctor _ _ _ _ ps fds rs => by
    simp [KExpr.beq, KExpr.beqArr_refl ps, KExpr.beqArr_refl fds, KExpr.beqArr_refl rs]
  | .recr _ _ _ _ ps ms mins is maj => by
    simp [KExpr.beq, KExpr.beqArr_refl ps, KExpr.beqArr_refl ms,
      KExpr.beqArr_refl mins, KExpr.beqArr_refl is, KExpr.beq_refl maj]
  | .quot _ _ α r => by simp [KExpr.beq, KExpr.beq_refl α, KExpr.beq_refl r]
  | .quotMk _ _ α r a => by simp [KExpr.beq, KExpr.beq_refl α, KExpr.beq_refl r, KExpr.beq_refl a]
  | .quotLift _ _ _ α r β f h a => by
    simp [KExpr.beq, KExpr.beq_refl α, KExpr.beq_refl r, KExpr.beq_refl β,
      KExpr.beq_refl f, KExpr.beq_refl h, KExpr.beq_refl a]
  | .quotInd _ _ α r β f a => by
    simp [KExpr.beq, KExpr.beq_refl α, KExpr.beq_refl r, KExpr.beq_refl β,
      KExpr.beq_refl f, KExpr.beq_refl a]
  | .app f a => by simp [KExpr.beq, KExpr.beq_refl f, KExpr.beq_refl a]
  | .lam t b => by simp [KExpr.beq, KExpr.beq_refl t, KExpr.beq_refl b]
  | .forallE t b => by simp [KExpr.beq, KExpr.beq_refl t, KExpr.beq_refl b]
  | .letE t v b => by simp [KExpr.beq, KExpr.beq_refl t, KExpr.beq_refl v, KExpr.beq_refl b]

theorem KExpr.beqList_refl : ∀ (xs : List KExpr), KExpr.beqList xs xs = true
  | [] => rfl
  | x :: xs => by simp [KExpr.beqList, KExpr.beq_refl x, KExpr.beqList_refl xs]

theorem KExpr.beqArr_refl : ∀ (xs : Array KExpr), KExpr.beqArr xs xs = true
  | ⟨xs⟩ => KExpr.beqList_refl xs
end

instance : LawfulBEq KExpr where
  eq_of_beq h := KExpr.eq_of_beq h
  rfl {a} := KExpr.beq_refl a

def hashSumNat : Sum Nat Nat → UInt64
  | .inl n => mixHash 101 (Hashable.hash n)
  | .inr n => mixHash 102 (Hashable.hash n)

mutual
def KExpr.hash : KExpr → UInt64
  | .bvar i => mixHash 1 (Hashable.hash i)
  | .sort l => mixHash 2 (Hashable.hash l)
  | .const p ls => mixHash 3 (mixHash (Hashable.hash p) (Hashable.hash ls))
  | .ind p s ls ps is =>
    mixHash 4 (mixHash (Hashable.hash p) (mixHash (Hashable.hash s)
      (mixHash (Hashable.hash ls) (mixHash (KExpr.hashArr ps) (KExpr.hashArr is)))))
  | .ctor p s c ls ps fds rs =>
    mixHash 5 (mixHash (Hashable.hash p) (mixHash (Hashable.hash s) (mixHash (Hashable.hash c)
      (mixHash (Hashable.hash ls) (mixHash (KExpr.hashArr ps)
        (mixHash (KExpr.hashArr fds) (KExpr.hashArr rs)))))))
  | .recr p s ls l ps ms mins is maj =>
    mixHash 6 (mixHash (Hashable.hash p) (mixHash (hashSumNat s) (mixHash (Hashable.hash ls)
      (mixHash (Hashable.hash l) (mixHash (KExpr.hashArr ps) (mixHash (KExpr.hashArr ms)
        (mixHash (KExpr.hashArr mins) (mixHash (KExpr.hashArr is) (KExpr.hash maj)))))))))
  | .quot p l α r =>
    mixHash 7 (mixHash (Hashable.hash p) (mixHash (Hashable.hash l)
      (mixHash (KExpr.hash α) (KExpr.hash r))))
  | .quotMk p l α r a =>
    mixHash 8 (mixHash (Hashable.hash p) (mixHash (Hashable.hash l)
      (mixHash (KExpr.hash α) (mixHash (KExpr.hash r) (KExpr.hash a)))))
  | .quotLift p l₁ l₂ α r β f h a =>
    mixHash 9 (mixHash (Hashable.hash p) (mixHash (Hashable.hash l₁) (mixHash (Hashable.hash l₂)
      (mixHash (KExpr.hash α) (mixHash (KExpr.hash r) (mixHash (KExpr.hash β)
        (mixHash (KExpr.hash f) (mixHash (KExpr.hash h) (KExpr.hash a)))))))))
  | .quotInd p l α r β f a =>
    mixHash 10 (mixHash (Hashable.hash p) (mixHash (Hashable.hash l)
      (mixHash (KExpr.hash α) (mixHash (KExpr.hash r) (mixHash (KExpr.hash β)
        (mixHash (KExpr.hash f) (KExpr.hash a)))))))
  | .app f a => mixHash 11 (mixHash (KExpr.hash f) (KExpr.hash a))
  | .lam t b => mixHash 12 (mixHash (KExpr.hash t) (KExpr.hash b))
  | .forallE t b => mixHash 13 (mixHash (KExpr.hash t) (KExpr.hash b))
  | .letE t v b => mixHash 14 (mixHash (KExpr.hash t) (mixHash (KExpr.hash v) (KExpr.hash b)))

def KExpr.hashList : List KExpr → UInt64
  | [] => 17
  | x :: xs => mixHash (KExpr.hash x) (KExpr.hashList xs)

def KExpr.hashArr : Array KExpr → UInt64
  | ⟨xs⟩ => KExpr.hashList xs
end

instance : Hashable KExpr := ⟨KExpr.hash⟩

instance : LawfulHashable KExpr where
  hash_eq a b h := by rw [eq_of_beq h]

mutual
theorem VEnv.beq_refl : ∀ (ρ : VEnv), VEnv.beq ρ ρ = true
  | .mk ls vs => by simp [VEnv.beq, Val.beqList_refl vs]

theorem VHead.beq_refl : ∀ (vh : VHead), VHead.beq vh vh = true
  | .var _ t => by simp [VHead.beq, Val.beq_refl t]
  | .const _ _ => by simp [VHead.beq]
  | .ind _ _ _ ps is => by
    simp [VHead.beq, Val.beqArr_refl ps, Val.beqArr_refl is]
  | .ctor _ _ _ _ ps fds rs => by
    simp [VHead.beq, Val.beqArr_refl ps, Val.beqArr_refl fds, Val.beqArr_refl rs]
  | .recr _ _ _ _ ps ms mins is maj => by
    simp [VHead.beq, Val.beqArr_refl ps, Val.beqArr_refl ms,
      Val.beqArr_refl mins, Val.beqArr_refl is, Val.beq_refl maj]
  | .structProj _ _ _ _ ps maj => by
    simp [VHead.beq, Val.beqArr_refl ps, Val.beq_refl maj]
  | .quot _ _ α r => by simp [VHead.beq, Val.beq_refl α, Val.beq_refl r]
  | .quotMk _ _ α r a => by simp [VHead.beq, Val.beq_refl α, Val.beq_refl r, Val.beq_refl a]
  | .quotLift _ _ _ α r β f h a => by
    simp [VHead.beq, Val.beq_refl α, Val.beq_refl r, Val.beq_refl β,
      Val.beq_refl f, Val.beq_refl h, Val.beq_refl a]
  | .quotInd _ _ α r β f a => by
    simp [VHead.beq, Val.beq_refl α, Val.beq_refl r, Val.beq_refl β,
      Val.beq_refl f, Val.beq_refl a]

theorem Val.beq_refl : ∀ (v : Val), Val.beq v v = true
  | .sort _ => by simp [Val.beq]
  | .lam d ρ b => by simp [Val.beq, KExpr.beq_refl d, VEnv.beq_refl ρ, KExpr.beq_refl b]
  | .pi d ρ b => by simp [Val.beq, KExpr.beq_refl d, VEnv.beq_refl ρ, KExpr.beq_refl b]
  | .lamType d ρ b => by simp [Val.beq, Val.beq_refl d, VEnv.beq_refl ρ, KExpr.beq_refl b]
  | .neutral h sp => by simp [Val.beq, VHead.beq_refl h, Val.beqList_refl sp]

theorem Val.beqList_refl : ∀ (xs : List Val), Val.beqList xs xs = true
  | [] => by simp [Val.beqList]
  | x :: xs => by simp [Val.beqList, Val.beq_refl x, Val.beqList_refl xs]

theorem Val.beqArr_refl : ∀ (xs : Array Val), Val.beqArr xs xs = true
  | ⟨xs⟩ => by simpa [Val.beqArr] using Val.beqList_refl xs
end

instance : LawfulBEq VEnv where
  eq_of_beq h := VEnv.eq_of_beq h
  rfl {a} := VEnv.beq_refl a

instance : LawfulBEq VHead where
  eq_of_beq h := VHead.eq_of_beq h
  rfl {a} := VHead.beq_refl a

instance : LawfulBEq Val where
  eq_of_beq h := Val.eq_of_beq h
  rfl {a} := Val.beq_refl a

mutual
def VEnv.hash : VEnv → UInt64
  | .mk ls vs => mixHash 21 (mixHash (Hashable.hash ls) (Val.hashList vs))
termination_by ρ => sizeOf ρ

def VHead.hash : VHead → UInt64
  | .var l t => mixHash 31 (mixHash (Hashable.hash l) (Val.hash t))
  | .const p ls => mixHash 32 (mixHash (Hashable.hash p) (Hashable.hash ls))
  | .ind p s ls ps is =>
    mixHash 33 (mixHash (Hashable.hash p) (mixHash (Hashable.hash s)
      (mixHash (Hashable.hash ls) (mixHash (Val.hashArr ps) (Val.hashArr is)))))
  | .ctor p s c ls ps fds rs =>
    mixHash 34 (mixHash (Hashable.hash p) (mixHash (Hashable.hash s) (mixHash (Hashable.hash c)
      (mixHash (Hashable.hash ls) (mixHash (Val.hashArr ps)
        (mixHash (Val.hashArr fds) (Val.hashArr rs)))))))
  | .recr p s ls l ps ms mins is maj =>
    mixHash 35 (mixHash (Hashable.hash p) (mixHash (hashSumNat s) (mixHash (Hashable.hash ls)
      (mixHash (Hashable.hash l) (mixHash (Val.hashArr ps) (mixHash (Val.hashArr ms)
        (mixHash (Val.hashArr mins) (mixHash (Val.hashArr is) (Val.hash maj)))))))))
  | .structProj p s f ls ps maj =>
    mixHash 36 (mixHash (Hashable.hash p) (mixHash (Hashable.hash s) (mixHash (Hashable.hash f)
      (mixHash (Hashable.hash ls) (mixHash (Val.hashArr ps) (Val.hash maj))))))
  | .quot p l α r =>
    mixHash 37 (mixHash (Hashable.hash p) (mixHash (Hashable.hash l)
      (mixHash (Val.hash α) (Val.hash r))))
  | .quotMk p l α r a =>
    mixHash 38 (mixHash (Hashable.hash p) (mixHash (Hashable.hash l)
      (mixHash (Val.hash α) (mixHash (Val.hash r) (Val.hash a)))))
  | .quotLift p l₁ l₂ α r β f h a =>
    mixHash 39 (mixHash (Hashable.hash p) (mixHash (Hashable.hash l₁) (mixHash (Hashable.hash l₂)
      (mixHash (Val.hash α) (mixHash (Val.hash r) (mixHash (Val.hash β)
        (mixHash (Val.hash f) (mixHash (Val.hash h) (Val.hash a)))))))))
  | .quotInd p l α r β f a =>
    mixHash 40 (mixHash (Hashable.hash p) (mixHash (Hashable.hash l)
      (mixHash (Val.hash α) (mixHash (Val.hash r) (mixHash (Val.hash β)
        (mixHash (Val.hash f) (Val.hash a)))))))
termination_by vh => sizeOf vh

def Val.hash : Val → UInt64
  | .sort l => mixHash 41 (Hashable.hash l)
  | .lam d ρ b => mixHash 42 (mixHash (KExpr.hash d) (mixHash (VEnv.hash ρ) (KExpr.hash b)))
  | .pi d ρ b => mixHash 43 (mixHash (KExpr.hash d) (mixHash (VEnv.hash ρ) (KExpr.hash b)))
  | .lamType d ρ b => mixHash 44 (mixHash (Val.hash d) (mixHash (VEnv.hash ρ) (KExpr.hash b)))
  | .neutral h sp => mixHash 45 (mixHash (VHead.hash h) (Val.hashList sp))
termination_by v => sizeOf v

def Val.hashList : List Val → UInt64
  | [] => 47
  | x :: xs => mixHash (Val.hash x) (Val.hashList xs)
termination_by xs => sizeOf xs

def Val.hashArr : Array Val → UInt64
  | ⟨xs⟩ => Val.hashList xs
termination_by xs => sizeOf xs
end

instance : Hashable VEnv := ⟨VEnv.hash⟩
instance : Hashable VHead := ⟨VHead.hash⟩
instance : Hashable Val := ⟨Val.hash⟩

instance : LawfulHashable VEnv where
  hash_eq a b h := by rw [eq_of_beq h]

instance : LawfulHashable VHead where
  hash_eq a b h := by rw [eq_of_beq h]

instance : LawfulHashable Val where
  hash_eq a b h := by rw [eq_of_beq h]

/-! ### Strengthened environment typing invariant (`EnvTypedAt`) -/

/-- Strengthened substitution typing against a caller's source telescope `Δ` and per-slot
let definitions `defs`. For every slot `i`:
1. `σ i` has the substituted declared type `(Δ.get i){ls}[σ]` in `E[Γ]`, and
2. if slot `i` is a let-binding `defs i = some d`, `σ i` is definitionally equal to the
   weakened, level-instantiated, substituted definition `d` at that type. -/
def EnvTypedAt {ζ : Sigs} (E : Env ζ) {ℓ₀ ℓ k n : Nat}
    (Δ : Ctx ζ ℓ₀ 0 k) (defs : (i : Fin k) → Option (Expr ζ ℓ₀ i.val))
    (ls : Fin ℓ₀ → Level ℓ) (Γ : Ctx ζ ℓ 0 n) (σ : Subst ζ ℓ k n) : Prop :=
  (∀ i : Fin k, E[Γ] ⊢ σ i : (Δ.get i){ls}.subst σ) ∧
  (∀ (i : Fin k) (d : Expr ζ ℓ₀ i.val), defs i = some d →
    E[Γ] ⊢ σ i ≡ (d.rename (Fin.castLE (Nat.le_of_lt i.isLt))){ls}.subst σ : (Δ.get i){ls}.subst σ)

theorem EnvTypedAt.toEnvTyped {ζ : Sigs} {E : Env ζ} {ℓ₀ ℓ k n : Nat}
    {Δ : Ctx ζ ℓ₀ 0 k} {defs : (i : Fin k) → Option (Expr ζ ℓ₀ i.val)}
    {ls : Fin ℓ₀ → Level ℓ} {Γ : Ctx ζ ℓ 0 n} {σ : Subst ζ ℓ k n}
    (h : EnvTypedAt E Δ defs ls Γ σ) : EnvTyped E Γ σ :=
  fun i => ⟨(Δ.get i){ls}.subst σ, h.1 i⟩

theorem EnvTypedAt.nil {ζ : Sigs} {E : Env ζ} {ℓ₀ ℓ n : Nat}
    (ls : Fin ℓ₀ → Level ℓ) (Γ : Ctx ζ ℓ 0 n) :
    EnvTypedAt E (.nil : Ctx ζ ℓ₀ 0 0) (fun i => i.elim0) ls Γ Fin.elim0 :=
  ⟨fun i => i.elim0, fun i => i.elim0⟩

theorem EnvTypedAt.wk {ζ : Sigs} {E : Env ζ} {ℓ₀ ℓ k n : Nat}
    {Δ : Ctx ζ ℓ₀ 0 k} {defs : (i : Fin k) → Option (Expr ζ ℓ₀ i.val)}
    {ls : Fin ℓ₀ → Level ℓ} {Γ : Ctx ζ ℓ 0 n} {A : Expr ζ ℓ n} {σ : Subst ζ ℓ k n}
    (h : EnvTypedAt E Δ defs ls Γ σ) :
    EnvTypedAt E Δ defs ls (Γ.snoc A) (fun i => (σ i).wk) := by
  have hwkSub : ∀ (e : Expr ζ ℓ k), (e.subst σ).wk = e.subst (fun i => (σ i).wk) := by
    intro e
    rw [Expr.wk, Expr.wkFrom, Expr.subst_rename]
    rfl
  refine ⟨fun i => ?_, fun i d hd => ?_⟩
  · have h1 := (h.1 i).wk A
    rwa [hwkSub] at h1
  · have h1 := (h.2 i d hd).wk A
    rwa [hwkSub, hwkSub] at h1

theorem EnvTypedAt.pushVar {ζ : Sigs} {E : Env ζ} {ℓ₀ ℓ k n : Nat}
    {Δ : Ctx ζ ℓ₀ 0 k} {defs : (i : Fin k) → Option (Expr ζ ℓ₀ i.val)}
    {ls : Fin ℓ₀ → Level ℓ} {Γ : Ctx ζ ℓ 0 n} {A_src : Expr ζ ℓ₀ k} {A : Expr ζ ℓ n}
    {σ : Subst ζ ℓ k n}
    (hΓA : E[Γ.snoc A] ⊢ ok)
    (hAeq : E[Γ] ⊢ A_src{ls}.subst σ ≡ A typ)
    (h : EnvTypedAt E Δ defs ls Γ σ) :
    EnvTypedAt E (Δ.snoc A_src)
      (Fin.lastCases (motive := fun i => Option (Expr ζ ℓ₀ i.val)) none defs)
      ls (Γ.snoc A) σ.lift := by
  refine ⟨fun i => ?_, fun i d hd => ?_⟩
  · cases i using Fin.lastCases with
    | last =>
      rw [Subst.lift_last]
      have hget : (Δ.snoc A_src).get (Fin.last k) = A_src.wk := by simp [Ctx.get]
      rw [hget, Expr.instL_wk, Expr.wk_subst_lift]
      have hvar : E[Γ.snoc A] ⊢ .var (Fin.last n) : A.wk := CtxWF.varLast hΓA
      have hAeqWk : E[Γ.snoc A] ⊢ (A_src{ls}.subst σ).wk ≡ A.wk typ :=
        Relation.TransGen.lift Expr.wk (fun _ _ ⟨u, hu⟩ => ⟨u, hu.wk A⟩) _ _ hAeq
      exact hAeqWk.symm.conv hvar
    | cast j =>
      rw [Subst.lift_castSucc, Ctx.get_castSucc, Expr.instL_wk, Expr.wk_subst_lift]
      exact (h.1 j).wk A
  · cases i using Fin.lastCases with
    | last => simp [Fin.lastCases_last] at hd
    | cast j =>
      simp only [Fin.lastCases_castSucc] at hd
      rw [Subst.lift_castSucc, Ctx.get_castSucc, Expr.instL_wk, Expr.wk_subst_lift]
      have hren : d.rename (Fin.castLE (Nat.le_of_lt j.castSucc.isLt)) =
          (d.rename (Fin.castLE (Nat.le_of_lt j.isLt))).wk := by
        rw [Expr.wk, Expr.wkFrom, Expr.rename_rename]
        congr 1; funext v; apply Fin.ext; simp only [Ren.comp, Ren.wkFrom, Fin.val_castLE]
        split
        · rfl
        · omega
      rw [hren, Expr.instL_wk, Expr.wk_subst_lift]
      exact (h.2 j d hd).wk A

theorem EnvTypedAt.pushLet {ζ : Sigs} {E : Env ζ} {ℓ₀ ℓ k n : Nat}
    {Δ : Ctx ζ ℓ₀ 0 k} {defs : (i : Fin k) → Option (Expr ζ ℓ₀ i.val)}
    {ls : Fin ℓ₀ → Level ℓ} {Γ : Ctx ζ ℓ 0 n} {A_src v_src : Expr ζ ℓ₀ k}
    {v' : Expr ζ ℓ n} {σ : Subst ζ ℓ k n}
    (hv' : E[Γ] ⊢ v' : A_src{ls}.subst σ)
    (heq : E[Γ] ⊢ v' ≡ v_src{ls}.subst σ : A_src{ls}.subst σ)
    (h : EnvTypedAt E Δ defs ls Γ σ) :
    EnvTypedAt E (Δ.snoc A_src)
      (Fin.lastCases (motive := fun i => Option (Expr ζ ℓ₀ i.val)) (some v_src) defs)
      ls Γ (Fin.snoc σ v') := by
  have hwkSnoc : ∀ (e : Expr ζ ℓ₀ k), e.wk{ls}.subst (Fin.snoc σ v') = e{ls}.subst σ := by
    intro e
    rw [Expr.instL_wk, Expr.wk, Expr.wkFrom, Expr.rename_subst]
    congr 1; funext v; simp [Subst.precomp, Ren.wkFrom, Fin.snoc_castSucc]
  refine ⟨fun i => ?_, fun i d hd => ?_⟩
  · cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      have hget : (Δ.snoc A_src).get (Fin.last k) = A_src.wk := by simp [Ctx.get]
      rw [hget, hwkSnoc]
      exact hv'
    | cast j =>
      rw [Fin.snoc_castSucc, Ctx.get_castSucc, hwkSnoc]
      exact h.1 j
  · cases i using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last, Option.some.injEq] at hd
      subst hd
      rw [Fin.snoc_last]
      have hget : (Δ.snoc A_src).get (Fin.last k) = A_src.wk := by simp [Ctx.get]
      rw [hget, hwkSnoc]
      have hren : v_src.rename (Fin.castLE (Nat.le_of_lt (Fin.last k).isLt)) = v_src.wk := by
        rw [Expr.wk, Expr.wkFrom]; congr 1; funext v; apply Fin.ext; simp [Ren.wkFrom]
      rw [hren, hwkSnoc]
      exact heq
    | cast j =>
      simp only [Fin.lastCases_castSucc] at hd
      rw [Fin.snoc_castSucc, Ctx.get_castSucc, hwkSnoc]
      have hren : d.rename (Fin.castLE (Nat.le_of_lt j.castSucc.isLt)) =
          (d.rename (Fin.castLE (Nat.le_of_lt j.isLt))).wk := by
        rw [Expr.wk, Expr.wkFrom, Expr.rename_rename]
        congr 1; funext v; apply Fin.ext; simp only [Ren.comp, Ren.wkFrom, Fin.val_castLE]
        split
        · rfl
        · omega
      rw [hren, hwkSnoc]
      exact h.2 j d hd

/-! ### Pure runtime memoisation store (`Store`) and `StoreM` combinators -/

/-- Exact-key memoisation store for the value-based Lean kernel.
All keys are exact structural values (`LawfulBEq` + `LawfulHashable`).
`equalCache` stores strong definitional equalities (`ConvPost`), allowing hits directly at
opened lambda body roots (removable check #4). -/
structure Store where
  evalCache : Std.HashMap (KExpr × VEnv) Val := {}
  whnfCache : Std.HashMap (Bool × Nat × Val) Val := {}
  inferValCache : Std.HashMap (Nat × Val) Val := {}
  inferOnlyCache : Std.HashMap (Nat × KExpr × VEnv) Val := {}
  inferCache : Std.HashMap (Nat × KExpr × VEnv) Val := {}
  equalCache : Std.HashMap (Nat × Val × Val) Unit := {}

instance : Inhabited Store := ⟨{}⟩

def Store.empty : Store := {}

/-- State-plus-failure monad over `Store` (plain function type for crisp proof unfolding). -/
abbrev StoreM (α : Type) := Store → Option (α × Store)

def StoreM.pure {α : Type} (a : α) : StoreM α := fun st => some (a, st)

def StoreM.bind {α β : Type} (x : StoreM α) (f : α → StoreM β) : StoreM β :=
  fun st => match x st with | some (a, st') => f a st' | none => none

def StoreM.fail {α : Type} : StoreM α := fun _ => none

def StoreM.guard (b : Bool) : StoreM Unit :=
  fun st => if b then some ((), st) else none

def StoreM.ofOption {α : Type} (o : Option α) : StoreM α :=
  fun st => match o with | some a => some (a, st) | none => none

def StoreM.guardConv (c : Store → Bool × Store) : StoreM Unit :=
  fun st =>
    let (res, st') := c st
    if res then some ((), st') else none

instance : Monad StoreM where
  pure := StoreM.pure
  bind := StoreM.bind

theorem storeM_pure_eq_some {α : Type} {a b : α} {st st' : Store}
    (h : (Pure.pure a : StoreM α) st = some (b, st')) : b = a ∧ st' = st := by
  simp only [Pure.pure, StoreM.pure, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem storeM_bind_eq_some {α β : Type} {x : StoreM α} {f : α → StoreM β}
    {st st'' : Store} {b : β}
    (h : (x >>= f) st = some (b, st'')) :
    ∃ a st', x st = some (a, st') ∧ f a st' = some (b, st'') := by
  change (match x st with | some (a, st') => f a st' | none => none) = some (b, st'') at h
  cases hx : x st with
  | none => rw [hx] at h; cases h
  | some p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem storeM_guard_bind_eq_some {β : Type} {b : Bool} {f : Unit → StoreM β}
    {st st' : Store} {r : β}
    (h : (StoreM.guard b >>= f) st = some (r, st')) :
    b = true ∧ f () st = some (r, st') := by
  obtain ⟨u, st₁, hg, hf⟩ := storeM_bind_eq_some h
  unfold StoreM.guard at hg
  cases hb : b with
  | false => rw [hb] at hg; cases hg
  | true =>
    rw [hb] at hg
    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hg
    cases hg.1; cases hg.2
    exact ⟨rfl, hf⟩

theorem storeM_ofOption_bind_eq_some {α β : Type} {o : Option α} {f : α → StoreM β}
    {st st' : Store} {r : β}
    (h : (StoreM.ofOption o >>= f) st = some (r, st')) :
    ∃ a, o = some a ∧ f a st = some (r, st') := by
  obtain ⟨a, st₁, ho, hf⟩ := storeM_bind_eq_some h
  unfold StoreM.ofOption at ho
  cases hopt : o with
  | none => rw [hopt] at ho; cases ho
  | some a₀ =>
    rw [hopt] at ho
    simp only [Option.some.injEq, Prod.mk.injEq] at ho
    cases ho.1; cases ho.2
    exact ⟨a, rfl, hf⟩

theorem storeM_guardConv_bind_eq_some {β : Type} {c : Store → Bool × Store}
    {f : Unit → StoreM β} {st st'' : Store} {r : β}
    (h : (StoreM.guardConv c >>= f) st = some (r, st'')) :
    ∃ st', c st = (true, st') ∧ f () st' = some (r, st'') := by
  obtain ⟨u, st₁, hg, hf⟩ := storeM_bind_eq_some h
  unfold StoreM.guardConv at hg
  cases hc : c st with
  | mk res st' =>
    rw [hc] at hg; dsimp only at hg
    cases res with
    | false => simp at hg
    | true =>
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hg
      cases hg.2
      exact ⟨st₁, rfl, hf⟩

theorem storeM_fail_ne_some {α : Type} {st st' : Store} {a : α}
    (h : (StoreM.fail : StoreM α) st = some (a, st')) : False := by
  cases h

/-- Map a stateful fallible operation over an array, threading `Store`. -/
def mapMStore {α β : Type} (f : α → StoreM β) (xs : Array α) (st : Store) :
    Option (Array β × Store) :=
  let rec go (i : Nat) (acc : Array β) (st : Store) : Option (Array β × Store) :=
    if h : i < xs.size then
      match f xs[i] st with
      | some (b, st') => go (i + 1) (acc.push b) st'
      | none => none
    else some (acc, st)
  termination_by xs.size - i
  go 0 (Array.mkEmpty xs.size) st

theorem mapMStore_sound {α β : Type} {Inv : Store → Prop} {P : α → β → Prop}
    {f : α → StoreM β} {xs : Array α} {ys : Array β} {st st' : Store}
    (hInv : Inv st)
    (hf : ∀ x b st₁ st₂, Inv st₁ → f x st₁ = some (b, st₂) → P x b ∧ Inv st₂)
    (hmap : mapMStore f xs st = some (ys, st')) :
    ∃ hsz : ys.size = xs.size,
      (∀ (j : Nat) (hj : j < xs.size), P xs[j] (ys[j]'(hsz.symm ▸ hj))) ∧ Inv st' := by
  unfold mapMStore at hmap
  suffices hgo : ∀ (i : Nat) (hi : i ≤ xs.size) (acc : Array β) (haccSz : acc.size = i) (st₁ : Store),
      (∀ (j : Nat) (hj : j < i), P (xs[j]'(by omega)) (acc[j]'(by omega))) →
      Inv st₁ →
      mapMStore.go f xs i acc st₁ = some (ys, st') →
      ∃ hsz : ys.size = xs.size,
        (∀ (j : Nat) (hj : j < xs.size), P xs[j] (ys[j]'(hsz.symm ▸ hj))) ∧ Inv st' by
    exact hgo 0 (Nat.zero_le _) (Array.mkEmpty xs.size) (by simp) st (fun _ hj => by omega) hInv hmap
  intro i hi acc haccSz st₁ haccP hInv₁ hrun
  induction hrem : xs.size - i generalizing i acc st₁ with
  | zero =>
    have hieq : i = xs.size := by omega
    subst hieq
    unfold mapMStore.go at hrun
    simp only [lt_irrefl, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨haccSz, fun j hj => haccP j hj, hInv₁⟩
  | succ k ih =>
    have hilt : i < xs.size := by omega
    unfold mapMStore.go at hrun
    simp only [hilt, ↓reduceDIte] at hrun
    cases hfx : f xs[i] st₁ with
    | none => rw [hfx] at hrun; cases hrun
    | some p =>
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

theorem mapMStore_inv {α β : Type} {Inv : Store → Prop}
    {f : α → StoreM β} {xs : Array α} {ys : Array β} {st st' : Store}
    (hInv : Inv st)
    (hf : ∀ x b st₁ st₂, Inv st₁ → f x st₁ = some (b, st₂) → Inv st₂)
    (hmap : mapMStore f xs st = some (ys, st')) :
    Inv st' :=
  (mapMStore_sound (P := fun _ _ => True) hInv (fun x b s₁ s₂ hi h => ⟨trivial, hf x b s₁ s₂ hi h⟩) hmap).2.2

theorem mapMStore_eq_some {α β : Type} {Inv : Store → Prop}
    {f : α → StoreM β} {xs : Array α} {ys : Array β} {st st' : Store}
    (hInv : Inv st)
    (hf : ∀ x b s₁ s₂, Inv s₁ → f x s₁ = some (b, s₂) → Inv s₂)
    (hmap : mapMStore f xs st = some (ys, st')) :
    Inv st' ∧ ys.size = xs.size ∧
      ∀ (i : Nat) (hi : i < xs.size) (ho : i < ys.size),
        ∃ s₁ s₂, Inv s₁ ∧ Inv s₂ ∧ f xs[i] s₁ = some (ys[i], s₂) := by
  obtain ⟨hsz, hget, hInv'⟩ := mapMStore_sound
    (P := fun x y => ∃ s₁ s₂, Inv s₁ ∧ Inv s₂ ∧ f x s₁ = some (y, s₂))
    hInv (fun x b s₁ s₂ h1 hfx => ⟨⟨s₁, s₂, h1, hf x b s₁ s₂ h1 hfx, hfx⟩, hf x b s₁ s₂ h1 hfx⟩) hmap
  exact ⟨hInv', hsz, fun i hi _ => hget i hi⟩

/-- Left-fold a stateful fallible operation over an array, threading `Store`. -/
def foldlMStore {α β : Type} (f : α → β → StoreM α) (init : α) (xs : Array β) (st : Store) :
    Option (α × Store) :=
  let rec go (i : Nat) (acc : α) (st : Store) : Option (α × Store) :=
    if h : i < xs.size then
      match f acc xs[i] st with
      | some (acc', st') => go (i + 1) acc' st'
      | none => none
    else some (acc, st)
  termination_by xs.size - i
  go 0 init st

theorem foldlMStore_inv {α β : Type} {Inv : Store → Prop}
    {f : α → β → StoreM α} {init res : α} {xs : Array β} {st st' : Store}
    (hInv : Inv st)
    (hf : ∀ acc x acc' st₁ st₂, Inv st₁ → f acc x st₁ = some (acc', st₂) → Inv st₂)
    (hfold : foldlMStore f init xs st = some (res, st')) :
    Inv st' := by
  unfold foldlMStore at hfold
  suffices hgo : ∀ (i : Nat) (hi : i ≤ xs.size) (acc : α) (st₁ : Store),
      Inv st₁ → foldlMStore.go f xs i acc st₁ = some (res, st') → Inv st' by
    exact hgo 0 (Nat.zero_le _) init st hInv hfold
  intro i hi acc st₁ hInv₁ hrun
  induction hrem : xs.size - i generalizing i acc st₁ with
  | zero =>
    have hieq : i = xs.size := by omega
    subst hieq
    unfold foldlMStore.go at hrun
    simp only [lt_irrefl, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨_, rfl⟩ := hrun
    exact hInv₁
  | succ k ih =>
    have hilt : i < xs.size := by omega
    unfold foldlMStore.go at hrun
    simp only [hilt, ↓reduceDIte] at hrun
    cases hfx : f acc xs[i] st₁ with
    | none => rw [hfx] at hrun; cases hrun
    | some p =>
      rw [hfx] at hrun
      exact ih (i + 1) (by omega) p.1 p.2 (hf acc xs[i] p.1 st₁ p.2 hInv₁ hfx) hrun (by omega)

theorem foldlMStore_eq_some {α β : Type} {Inv : Store → Prop}
    {f : α → β → StoreM α} {init out : α} {xs : Array β} {st st' : Store}
    (hInv : Inv st)
    (hf : ∀ acc x acc' s₁ s₂, Inv s₁ → f acc x s₁ = some (acc', s₂) → Inv s₂)
    (h : foldlMStore f init xs st = some (out, st')) :
    Inv st' ∧
      ∃ (steps : Fin (xs.size + 1) → α) (sts : Fin (xs.size + 1) → Store),
        steps ⟨0, Nat.zero_lt_succ _⟩ = init ∧
        sts ⟨0, Nat.zero_lt_succ _⟩ = st ∧
        steps (Fin.last xs.size) = out ∧
        sts (Fin.last xs.size) = st' ∧
        (∀ i : Fin (xs.size + 1), Inv (sts i)) ∧
        ∀ i : Fin xs.size,
          f (steps i.castSucc) xs[i] (sts i.castSucc) = some (steps i.succ, sts i.succ) := by
  unfold foldlMStore at h
  suffices hgo : ∀ (i : Nat) (hi : i ≤ xs.size) (acc : α) (st₁ : Store),
      Inv st₁ →
      foldlMStore.go f xs i acc st₁ = some (out, st') →
      Inv st' ∧
        ∃ (steps : Fin (xs.size + 1) → α) (sts : Fin (xs.size + 1) → Store),
          steps ⟨i, by omega⟩ = acc ∧
          sts ⟨i, by omega⟩ = st₁ ∧
          steps (Fin.last xs.size) = out ∧
          sts (Fin.last xs.size) = st' ∧
          (∀ j : Fin (xs.size + 1), i ≤ j.val → Inv (sts j)) ∧
          ∀ j : Fin xs.size, i ≤ j.val →
            f (steps j.castSucc) xs[j] (sts j.castSucc) = some (steps j.succ, sts j.succ) by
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
    simp only [lt_irrefl, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨hInv₁, fun _ => acc, fun _ => st₁, rfl, rfl, rfl, rfl,
      fun _ _ => hInv₁, fun j hj => by omega⟩
  | succ k ih =>
    have hilt : i < xs.size := by omega
    unfold foldlMStore.go at hrun
    simp only [hilt, ↓reduceDIte] at hrun
    cases hfx : f acc xs[i] st₁ with
    | none => rw [hfx] at hrun; cases hrun
    | some p =>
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
          change f acc xs[i] st₁ = some (steps ⟨i + 1, by omega⟩, sts ⟨i + 1, by omega⟩)
          rw [hnext, hsnext, hfx]
        · simp only [steps', sts', Fin.val_castSucc, hji, ↓reduceIte, Fin.val_succ,
            show ¬ (j.val + 1 = i) by omega]
          exact hstep j (by omega)

/-- Apply a stateful fallible binary function to a snoc-ordered spine (oldest/rightmost first). -/
def foldrSpineMStore {α β : Type} (f : α → β → StoreM α) (init : α) :
    List β → Store → Option (α × Store)
  | [], st => some (init, st)
  | a :: sp, st =>
    match foldrSpineMStore f init sp st with
    | some (acc, st₁) => f acc a st₁
    | none => none

theorem foldrSpineMStore_inv {α β : Type} {Inv : Store → Prop}
    {f : α → β → StoreM α} {init : α} :
    ∀ {sp : List β} {res : α} {st st' : Store},
      Inv st →
      (∀ acc x acc' st₁ st₂, Inv st₁ → f acc x st₁ = some (acc', st₂) → Inv st₂) →
      foldrSpineMStore f init sp st = some (res, st') →
      Inv st'
  | [], res, st, st', hInv, _, hfold => by
    simp only [foldrSpineMStore, Option.some.injEq, Prod.mk.injEq] at hfold
    obtain ⟨_, rfl⟩ := hfold; exact hInv
  | a :: sp, res, st, st', hInv, hf, hfold => by
    unfold foldrSpineMStore at hfold
    cases hmid : foldrSpineMStore f init sp st with
    | none => rw [hmid] at hfold; cases hfold
    | some p =>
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

theorem all2ArrStore_inv {α : Type} {Inv : Store → Prop}
    {p : α → α → Store → Bool × Store} {xs ys : Array α} {st st' : Store} {res : Bool}
    (hInv : Inv st)
    (hp : ∀ x y s₁ b s₂, Inv s₁ → p x y s₁ = (b, s₂) → Inv s₂)
    (hrun : all2ArrStore p xs ys st = (res, st')) :
    Inv st' :=
  (all2ArrStore_sound (P := fun _ _ => True) hInv
    (fun x y s₁ b s₂ hi h => ⟨hp x y s₁ b s₂ hi h, fun _ => trivial⟩) hrun).1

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

/-- Pairwise stateful boolean predicate on two lists of equal length, always preserving `Store`. -/
def all2ListStore {α : Type} (p : α → α → Store → Bool × Store) :
    List α → List α → Store → Bool × Store
  | [], [], st => (true, st)
  | x :: xs, y :: ys, st =>
    let (res, st₁) := p x y st
    if res then all2ListStore p xs ys st₁ else (false, st₁)
  | _, _, st => (false, st)

theorem all2ListStore_sound {α : Type} {Inv : Store → Prop} {P : α → α → Prop}
    {p : α → α → Store → Bool × Store} :
    ∀ {xs ys : List α} {st st' : Store} {res : Bool},
      Inv st →
      (∀ x y st₁ b st₂, Inv st₁ → p x y st₁ = (b, st₂) → Inv st₂ ∧ (b = true → P x y)) →
      all2ListStore p xs ys st = (res, st') →
      Inv st' ∧ (res = true → List.Forall₂ P xs ys)
  | [], [], st, st', res, hInv, _, hrun => by
    simp only [all2ListStore, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨hInv, fun _ => .nil⟩
  | x :: xs, y :: ys, st, st', res, hInv, hp, hrun => by
    unfold all2ListStore at hrun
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
        obtain ⟨hInv', hRest⟩ := all2ListStore_sound hInv₁ hp hrun
        exact ⟨hInv', fun hres => .cons (hPxy rfl) (hRest hres)⟩
  | [], _ :: _, st, st', res, hInv, _, hrun
  | _ :: _, [], st, st', res, hInv, _, hrun => by
    simp only [all2ListStore, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨hInv, fun h => by cases h⟩

theorem all2ListStore_inv {α : Type} {Inv : Store → Prop}
    {p : α → α → Store → Bool × Store} {xs ys : List α} {st st' : Store} {res : Bool}
    (hInv : Inv st)
    (hp : ∀ x y s₁ b s₂, Inv s₁ → p x y s₁ = (b, s₂) → Inv s₂)
    (hrun : all2ListStore p xs ys st = (res, st')) :
    Inv st' :=
  (all2ListStore_sound (P := fun _ _ => True) hInv
    (fun x y s₁ b s₂ hi h => ⟨hp x y s₁ b s₂ hi h, fun _ => trivial⟩) hrun).1

theorem all2ListStore_eq_true {α : Type} {Inv : Store → Prop}
    {p : α → α → Store → Bool × Store} :
    ∀ {xs ys : List α} {st st' : Store},
      Inv st →
      (∀ x y s₁ b s₂, Inv s₁ → p x y s₁ = (b, s₂) → Inv s₂) →
      all2ListStore p xs ys st = (true, st') →
      Inv st' ∧ xs.length = ys.length ∧
        ∀ (i : Nat) (hi₁ : i < xs.length) (hi₂ : i < ys.length),
          ∃ s₁ s₂, Inv s₁ ∧ Inv s₂ ∧ p xs[i] ys[i] s₁ = (true, s₂)
  | [], [], st, st', hInv, _, hrun => by
    simp only [all2ListStore, Prod.mk.injEq] at hrun
    obtain ⟨_, rfl⟩ := hrun
    exact ⟨hInv, rfl, fun _ hi _ => absurd hi (Nat.not_lt_zero _)⟩
  | x :: xs, y :: ys, st, st', hInv, hp, hrun => by
    unfold all2ListStore at hrun
    cases hxy : p x y st with
    | mk b s₁ =>
      rw [hxy] at hrun; dsimp only at hrun
      have hs₁ := hp x y st b s₁ hInv hxy
      cases b with
      | false => simp at hrun
      | true =>
        simp only [↓reduceIte] at hrun
        obtain ⟨hInv', hlen, hrest⟩ := all2ListStore_eq_true hs₁ hp hrun
        refine ⟨hInv', by simp [hlen], fun i hi₁ hi₂ => ?_⟩
        cases i with
        | zero => exact ⟨st, s₁, hInv, hs₁, hxy⟩
        | succ j => exact hrest j (by simpa using hi₁) (by simpa using hi₂)
  | [], _ :: _, _, _, _, _, hrun
  | _ :: _, [], _, _, _, _, hrun => by
    simp [all2ListStore] at hrun

/-- Stateful telescope argument checker threading `Store`. -/
def checkTeleStore (inferFn : KExpr → StoreM Val) (evalFn : KExpr → StoreM Val)
    (evalInFn : KExpr → VEnv → StoreM Val) (convFn : Val → Val → Store → Bool × Store)
    (ls : Array FLevel) (initVals : List Val)
    (tele args : Array KExpr) (st : Store) : Option (Array Val × Store) :=
  if h : tele.size = args.size then
    let rec go (i : Nat) (vals : List Val) (acc : Array Val) (st : Store) :
        Option (Array Val × Store) :=
      if hi : i < tele.size then
        let arg := args[i]'(by omega)
        match inferFn arg st with
        | some (tArg, st₁) =>
          match evalInFn tele[i] (VEnv.mk ls vals) st₁ with
          | some (tExp, st₂) =>
            let (res, st₃) := convFn tArg tExp st₂
            if res then
              match evalFn arg st₃ with
              | some (vArg, st₄) => go (i + 1) (vArg :: vals) (acc.push vArg) st₄
              | none => none
            else none
          | none => none
        | none => none
      else some (acc, st)
    termination_by tele.size - i
    go 0 initVals (Array.mkEmpty tele.size) st
  else none

theorem checkTeleStore_inv {Inv : Store → Prop}
    {inferFn : KExpr → StoreM Val} {evalFn : KExpr → StoreM Val}
    {evalInFn : KExpr → VEnv → StoreM Val} {convFn : Val → Val → Store → Bool × Store}
    {ls : Array FLevel} {initVals : List Val} {tele args : Array KExpr}
    {vs : Array Val} {st st' : Store}
    (hInv : Inv st)
    (hinfer : ∀ e v s₁ s₂, Inv s₁ → inferFn e s₁ = some (v, s₂) → Inv s₂)
    (heval : ∀ e v s₁ s₂, Inv s₁ → evalFn e s₁ = some (v, s₂) → Inv s₂)
    (hevalIn : ∀ e ρ v s₁ s₂, Inv s₁ → evalInFn e ρ s₁ = some (v, s₂) → Inv s₂)
    (hconv : ∀ v₁ v₂ b s₁ s₂, Inv s₁ → convFn v₁ v₂ s₁ = (b, s₂) → Inv s₂)
    (hrun : checkTeleStore inferFn evalFn evalInFn convFn ls initVals tele args st = some (vs, st')) :
    Inv st' := by
  unfold checkTeleStore at hrun
  by_cases hsz : tele.size = args.size
  · simp only [hsz, ↓reduceDIte] at hrun
    suffices hgo : ∀ (i : Nat) (hi : i ≤ tele.size) (vals : List Val) (acc : Array Val) (st₁ : Store),
        Inv st₁ →
        checkTeleStore.go inferFn evalFn evalInFn convFn ls tele args hsz i vals acc st₁ = some (vs, st') →
        Inv st' by
      exact hgo 0 (Nat.zero_le _) initVals (Array.mkEmpty tele.size) st hInv hrun
    intro i hi vals acc st₁ hInv₁ hrun'
    induction hrem : tele.size - i generalizing i vals acc st₁ with
    | zero =>
      have hieq : i = tele.size := by omega
      subst hieq
      unfold checkTeleStore.go at hrun'
      simp only [lt_irrefl, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hrun'
      obtain ⟨_, rfl⟩ := hrun'
      exact hInv₁
    | succ k ih =>
      have hilt : i < tele.size := by omega
      unfold checkTeleStore.go at hrun'
      simp only [hilt, ↓reduceDIte] at hrun'
      cases h1 : inferFn (args[i]'(by omega)) st₁ with
      | none => rw [h1] at hrun'; cases hrun'
      | some p1 =>
        rw [h1] at hrun'; dsimp only at hrun'
        have hInv2 := hinfer _ p1.1 st₁ p1.2 hInv₁ h1
        cases h2 : evalInFn tele[i] (VEnv.mk ls vals) p1.2 with
        | none => rw [h2] at hrun'; cases hrun'
        | some p2 =>
          rw [h2] at hrun'; dsimp only at hrun'
          have hInv3 := hevalIn _ _ p2.1 p1.2 p2.2 hInv2 h2
          cases h3 : convFn p1.1 p2.1 p2.2 with
          | mk b st₃ =>
            rw [h3] at hrun'; dsimp only at hrun'
            have hInv4 := hconv _ _ b p2.2 st₃ hInv3 h3
            cases b with
            | false => simp at hrun'
            | true =>
              simp only [↓reduceIte] at hrun'
              cases h4 : evalFn (args[i]'(by omega)) st₃ with
              | none => rw [h4] at hrun'; cases hrun'
              | some p4 =>
                rw [h4] at hrun'; dsimp only at hrun'
                have hInv5 := heval _ p4.1 st₃ p4.2 hInv4 h4
                exact ih (i + 1) (by omega) (p4.1 :: vals) (acc.push p4.1) p4.2 hInv5 hrun' (by omega)
  · simp only [hsz, ↓reduceDIte] at hrun; cases hrun

theorem checkTeleStore_eq_some {Inv : Store → Prop}
    {inferFn evalFn : KExpr → StoreM Val}
    {evalInFn : KExpr → VEnv → StoreM Val} {convFn : Val → Val → Store → Bool × Store}
    {ls : Array FLevel} {initVals : List Val} {tele args : Array KExpr}
    {out : Array Val} {st st' : Store}
    (hInv : Inv st)
    (hinfer : ∀ e v s₁ s₂, Inv s₁ → inferFn e s₁ = some (v, s₂) → Inv s₂)
    (heval : ∀ e v s₁ s₂, Inv s₁ → evalFn e s₁ = some (v, s₂) → Inv s₂)
    (hevalIn : ∀ e ρ v s₁ s₂, Inv s₁ → evalInFn e ρ s₁ = some (v, s₂) → Inv s₂)
    (hconv : ∀ v₁ v₂ b s₁ s₂, Inv s₁ → convFn v₁ v₂ s₁ = (b, s₂) → Inv s₂)
    (h : checkTeleStore inferFn evalFn evalInFn convFn ls initVals tele args st = some (out, st')) :
    Inv st' ∧ tele.size = args.size ∧ out.size = tele.size ∧
      ∀ (i : Nat) (hi : i < tele.size) (ha : i < args.size) (ho : i < out.size),
        ∃ tArg tExp s₁ s₂ s₃ s₄ s₅,
          Inv s₁ ∧ Inv s₂ ∧ Inv s₃ ∧ Inv s₄ ∧ Inv s₅ ∧
          inferFn args[i] s₁ = some (tArg, s₂) ∧
          evalInFn tele[i] (VEnv.mk ls ((out.extract 0 i).toList.reverse ++ initVals)) s₂ = some (tExp, s₃) ∧
          convFn tArg tExp s₃ = (true, s₄) ∧
          evalFn args[i] s₄ = some (out[i], s₅) := by
  unfold checkTeleStore at h
  by_cases hsz : tele.size = args.size
  · simp only [hsz, ↓reduceDIte] at h
    suffices hgo : ∀ (i : Nat) (vals : List Val) (acc : Array Val) (st₁ : Store),
        i ≤ tele.size →
        acc.size = i →
        vals = acc.toList.reverse ++ initVals →
        Inv st₁ →
        checkTeleStore.go inferFn evalFn evalInFn convFn ls tele args hsz i vals acc st₁ = some (out, st') →
        Inv st' ∧ out.size = tele.size ∧
        (∀ (j : Nat) (hj : j < i) (ho : j < out.size) (ha : j < acc.size), out[j] = acc[j]) ∧
        (∀ (j : Nat) (hge : i ≤ j) (hj : j < tele.size) (ha : j < args.size) (ho : j < out.size),
          ∃ tArg tExp s₁ s₂ s₃ s₄ s₅,
            Inv s₁ ∧ Inv s₂ ∧ Inv s₃ ∧ Inv s₄ ∧ Inv s₅ ∧
            inferFn args[j] s₁ = some (tArg, s₂) ∧
            evalInFn tele[j] (VEnv.mk ls ((out.extract 0 j).toList.reverse ++ initVals)) s₂ = some (tExp, s₃) ∧
            convFn tArg tExp s₃ = (true, s₄) ∧
            evalFn args[j] s₄ = some (out[j], s₅)) by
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
      simp only [lt_irrefl, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      exact ⟨hInv₁, hacc, fun _ _ _ _ => rfl, fun j hge hj _ _ => by omega⟩
    | succ k ih =>
      intro vals acc st₁ hle hacc hvals hInv₁ hg
      have hilt : i < tele.size := by omega
      unfold checkTeleStore.go at hg
      simp only [hilt, ↓reduceDIte] at hg
      cases h1 : inferFn (args[i]'(by omega)) st₁ with
      | none => rw [h1] at hg; cases hg
      | some p1 =>
        rw [h1] at hg; dsimp only at hg
        have hInv₂ := hinfer _ p1.1 st₁ p1.2 hInv₁ h1
        cases h2 : evalInFn tele[i] (VEnv.mk ls vals) p1.2 with
        | none => rw [h2] at hg; cases hg
        | some p2 =>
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
              | none => rw [h4] at hg; cases hg
              | some p4 =>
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
def WhnfPost {ζ : Sigs} (E : Env ζ) (ℓ depth : Nat) (v w : Val) : Prop :=
  ∀ {Γ : Ctx ζ ℓ 0 depth} {e : Expr ζ ℓ depth},
    E[Γ] ⊢ ok → Val.Rep E Γ v e → (∃ T, E[Γ] ⊢ e : T) →
    ∃ r : Expr ζ ℓ depth, Val.Rep E Γ w r ∧
      ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T

/-- Postcondition of `inferValM`: conditional infer-only on a represented typed value. -/
def InferValPost {ζ : Sigs} (E : Env ζ) (ℓ depth : Nat) (v vt : Val) : Prop :=
  ∀ {Γ : Ctx ζ ℓ 0 depth} {e T : Expr ζ ℓ depth},
    E[Γ] ⊢ ok → Val.Rep E Γ v e → E[Γ] ⊢ e : T →
    ∃ T' : Expr ζ ℓ depth, Val.Rep E Γ vt T' ∧ E[Γ] ⊢ e : T'

/-- Postcondition of `inferOnlyM`: conditional infer-only on a denoted typed expression. -/
def InferOnlyPost {ζ : Sigs} (E : Env ζ) (ℓ depth : Nat) (e : KExpr) (ρ : VEnv) (vt : Val) : Prop :=
  ∀ {ℓ₀ k : Nat} {Γ : Ctx ζ ℓ 0 depth} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k depth}
    {e' : Expr ζ ℓ₀ k} {T : Expr ζ ℓ depth},
    E[Γ] ⊢ ok → KExpr.Denotes E ℓ₀ k e e' → EnvRep E Γ ρ ls σ →
    E[Γ] ⊢ (e'{fun j => (⟦ls j⟧ : Level ℓ)}).subst σ : T →
    ∃ T' : Expr ζ ℓ depth, Val.Rep E Γ vt T' ∧ E[Γ] ⊢ (e'{fun j => (⟦ls j⟧ : Level ℓ)}).subst σ : T'

/-- Postcondition of `inferM`: full inference certifying denotation and typing of raw `KExpr`. -/
def InferPost {ζ : Sigs} (E : Env ζ) (ℓ depth : Nat) (e : KExpr) (ρ : VEnv) (vt : Val) : Prop :=
  ∀ {ℓ₀ k : Nat} {Γ : Ctx ζ ℓ 0 depth} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k depth},
    E[Γ] ⊢ ok → EnvRep E Γ ρ ls σ → EnvTyped E Γ σ →
    ∃ (e' : Expr ζ ℓ₀ k) (T' : Expr ζ ℓ depth),
      KExpr.Denotes E ℓ₀ k e e' ∧ Val.Rep E Γ vt T' ∧
      E[Γ] ⊢ (e'{fun j => (⟦ls j⟧ : Level ℓ)}).subst σ : T'

/-- Postcondition of `convM` (strong `DefEqSpec`): separately typed representatives are equal at `T₁`. -/
def ConvPost {ζ : Sigs} (E : Env ζ) (ℓ depth : Nat) (v₁ v₂ : Val) : Prop :=
  ∀ {Γ : Ctx ζ ℓ 0 depth} {e₁ e₂ T₁ T₂ : Expr ζ ℓ depth},
    E[Γ] ⊢ ok → Val.Rep E Γ v₁ e₁ → Val.Rep E Γ v₂ e₂ →
    E[Γ] ⊢ e₁ : T₁ → E[Γ] ⊢ e₂ : T₂ → E[Γ] ⊢ e₁ ≡ e₂ : T₁

theorem ConvPost.symm {ζ : Sigs} {E : Env ζ} {ℓ depth : Nat} {v₁ v₂ : Val}
    (hE : EnvWF E) (h : ConvPost E ℓ depth v₁ v₂) : ConvPost E ℓ depth v₂ v₁ := by
  intro Γ e₂ e₁ T₂ T₁ hΓ hr₂ hr₁ ht₂ ht₁
  exact Defeq.retype hE hΓ (h hΓ hr₁ hr₂ ht₁ ht₂).symm ht₂

/-- Semantic store invariant: every cached entry in all six maps satisfies its operation postcondition. -/
def StoreInv {ζ : Sigs} (E : Env ζ) (ℓ : Nat) (st : Store) : Prop :=
  (∀ (e : KExpr) (ρ : VEnv) (v : Val), st.evalCache[(e, ρ)]? = some v → EvalPost E ℓ e ρ v) ∧
  (∀ (ud : Bool) (d : Nat) (v w : Val), st.whnfCache[(ud, d, v)]? = some w → WhnfPost E ℓ d v w) ∧
  (∀ (d : Nat) (v vt : Val), st.inferValCache[(d, v)]? = some vt → InferValPost E ℓ d v vt) ∧
  (∀ (d : Nat) (e : KExpr) (ρ : VEnv) (vt : Val), st.inferOnlyCache[(d, e, ρ)]? = some vt → InferOnlyPost E ℓ d e ρ vt) ∧
  (∀ (d : Nat) (e : KExpr) (ρ : VEnv) (vt : Val), st.inferCache[(d, e, ρ)]? = some vt → InferPost E ℓ d e ρ vt) ∧
  (∀ (d : Nat) (v₁ v₂ : Val), st.equalCache[(d, v₁, v₂)]? = some () → ConvPost E ℓ d v₁ v₂)

theorem StoreInv.empty {ζ : Sigs} (E : Env ζ) (ℓ : Nat) : StoreInv E ℓ Store.empty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ h; simp [Store.empty] at h
  · intro _ _ _ _ h; simp [Store.empty] at h
  · intro _ _ _ h; simp [Store.empty] at h
  · intro _ _ _ _ h; simp [Store.empty] at h
  · intro _ _ _ _ h; simp [Store.empty] at h
  · intro _ _ _ h; simp [Store.empty] at h

theorem StoreInv.insertEval {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {st : Store}
    {e : KExpr} {ρ : VEnv} {v : Val}
    (hst : StoreInv E ℓ st) (hpost : EvalPost E ℓ e ρ v) :
    StoreInv E ℓ { st with evalCache := st.evalCache.insert (e, ρ) v } := by
  refine ⟨fun e' ρ' v' h => ?_, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
  rw [Std.HashMap.getElem?_insert] at h
  by_cases heq : ((e, ρ) == (e', ρ')) = true
  · simp only [heq, ↓reduceIte, Option.some.injEq] at h
    have hpair := Prod.mk.inj (eq_of_beq heq)
    cases hpair.1; cases hpair.2; cases h; exact hpost
  · simp only [heq] at h
    exact hst.1 e' ρ' v' h

theorem StoreInv.insertWhnf {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {st : Store}
    {ud : Bool} {d : Nat} {v w : Val}
    (hst : StoreInv E ℓ st) (hpost : WhnfPost E ℓ d v w) :
    StoreInv E ℓ { st with whnfCache := st.whnfCache.insert (ud, d, v) w } := by
  refine ⟨hst.1, fun ud' d' v' w' h => ?_, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
  rw [Std.HashMap.getElem?_insert] at h
  by_cases heq : ((ud, d, v) == (ud', d', v')) = true
  · simp only [heq, ↓reduceIte, Option.some.injEq] at h
    have hpair := eq_of_beq heq
    cases (Prod.mk.inj hpair).1
    have hpair2 := Prod.mk.inj (Prod.mk.inj hpair).2
    cases hpair2.1; cases hpair2.2
    cases h; exact hpost
  · simp only [heq] at h
    exact hst.2.1 ud' d' v' w' h

theorem StoreInv.insertInferVal {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {st : Store}
    {d : Nat} {v vt : Val}
    (hst : StoreInv E ℓ st) (hpost : InferValPost E ℓ d v vt) :
    StoreInv E ℓ { st with inferValCache := st.inferValCache.insert (d, v) vt } := by
  refine ⟨hst.1, hst.2.1, fun d' v' vt' h => ?_, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
  rw [Std.HashMap.getElem?_insert] at h
  by_cases heq : ((d, v) == (d', v')) = true
  · simp only [heq, ↓reduceIte, Option.some.injEq] at h
    have hpair := Prod.mk.inj (eq_of_beq heq)
    cases hpair.1; cases hpair.2; cases h; exact hpost
  · simp only [heq] at h
    exact hst.2.2.1 d' v' vt' h

theorem StoreInv.insertInferOnly {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {st : Store}
    {d : Nat} {e : KExpr} {ρ : VEnv} {vt : Val}
    (hst : StoreInv E ℓ st) (hpost : InferOnlyPost E ℓ d e ρ vt) :
    StoreInv E ℓ { st with inferOnlyCache := st.inferOnlyCache.insert (d, e, ρ) vt } := by
  refine ⟨hst.1, hst.2.1, hst.2.2.1, fun d' e' ρ' vt' h => ?_, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
  rw [Std.HashMap.getElem?_insert] at h
  by_cases heq : ((d, e, ρ) == (d', e', ρ')) = true
  · simp only [heq, ↓reduceIte, Option.some.injEq] at h
    have hpair := eq_of_beq heq
    cases (Prod.mk.inj hpair).1
    have hpair2 := Prod.mk.inj (Prod.mk.inj hpair).2
    cases hpair2.1; cases hpair2.2
    cases h; exact hpost
  · simp only [heq] at h
    exact hst.2.2.2.1 d' e' ρ' vt' h

theorem StoreInv.insertInfer {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {st : Store}
    {d : Nat} {e : KExpr} {ρ : VEnv} {vt : Val}
    (hst : StoreInv E ℓ st) (hpost : InferPost E ℓ d e ρ vt) :
    StoreInv E ℓ { st with inferCache := st.inferCache.insert (d, e, ρ) vt } := by
  refine ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, fun d' e' ρ' vt' h => ?_, hst.2.2.2.2.2⟩
  rw [Std.HashMap.getElem?_insert] at h
  by_cases heq : ((d, e, ρ) == (d', e', ρ')) = true
  · simp only [heq, ↓reduceIte, Option.some.injEq] at h
    have hpair := eq_of_beq heq
    cases (Prod.mk.inj hpair).1
    have hpair2 := Prod.mk.inj (Prod.mk.inj hpair).2
    cases hpair2.1; cases hpair2.2
    cases h; exact hpost
  · simp only [heq] at h
    exact hst.2.2.2.2.1 d' e' ρ' vt' h

theorem StoreInv.insertEqual {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {st : Store}
    {d : Nat} {v₁ v₂ : Val}
    (hst : StoreInv E ℓ st) (hpost : ConvPost E ℓ d v₁ v₂) :
    StoreInv E ℓ { st with equalCache := st.equalCache.insert (d, v₁, v₂) () } := by
  refine ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, fun d' v₁' v₂' h => ?_⟩
  rw [Std.HashMap.getElem?_insert] at h
  by_cases heq : ((d, v₁, v₂) == (d', v₁', v₂')) = true
  · have hpair := eq_of_beq heq
    cases (Prod.mk.inj hpair).1
    have hpair2 := Prod.mk.inj (Prod.mk.inj hpair).2
    cases hpair2.1; cases hpair2.2
    exact hpost
  · simp only [heq] at h
    exact hst.2.2.2.2.2 d' v₁' v₂' h

/-! ### Generic cache wrappers for `StoreM` and `convM` -/

/-- Generic exact-key memoisation wrapper for `StoreM` operations. -/
def withCache {K V : Type} [BEq K] [Hashable K]
    (cond : Bool) (get : Store → Std.HashMap K V)
    (put : Store → Std.HashMap K V → Store)
    (key : K) (run : StoreM V) (st : Store) : Option (V × Store) :=
  if cond then
    match (get st)[key]? with
    | some v => some (v, st)
    | none =>
      match run st with
      | some (v, st') => some (v, put st' ((get st').insert key v))
      | none => none
  else run st

theorem withCache_sound {K V : Type} [BEq K] [Hashable K]
    {Inv : Store → Prop} {Post : V → Prop}
    {cond : Bool} {get : Store → Std.HashMap K V} {put : Store → Std.HashMap K V → Store}
    {key : K} {run : StoreM V} {st st' : Store} {v : V}
    (hInv : Inv st)
    (hhit : ∀ s v₀, Inv s → (get s)[key]? = some v₀ → Post v₀)
    (hins : ∀ s v₀, Inv s → Post v₀ → Inv (put s ((get s).insert key v₀)))
    (hrunInv : ∀ v₀ s', run st = some (v₀, s') → Inv s')
    (hrunPost : ∀ v₀ s', run st = some (v₀, s') → Post v₀)
    (h : withCache cond get put key run st = some (v, st')) :
    Post v ∧ Inv st' := by
  unfold withCache at h
  cases cond with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨hrunPost v st' h, hrunInv v st' h⟩
  | true =>
    simp only [↓reduceIte] at h
    cases hlu : (get st)[key]? with
    | some v₀ =>
      rw [hlu] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hhit st v₀ hInv hlu, hInv⟩
    | none =>
      rw [hlu] at h
      cases hr : run st with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hp := hrunPost p.1 p.2 hr
        have hi := hrunInv p.1 p.2 hr
        exact ⟨hp, hins p.2 p.1 hi hp⟩

/-- Equality-cache wrapper for `convM`: structural reflexivity, symmetric `equalCache` hit
(including at opened lambda body roots), and positive caching on `true`. -/
def withConvCache (depth : Nat) (v₁ v₂ : Val) (run : Store → Bool × Store) (st : Store) :
    Bool × Store :=
  if v₁ == v₂ then (true, st)
  else if (st.equalCache[(depth, v₁, v₂)]?).isSome then (true, st)
  else if (st.equalCache[(depth, v₂, v₁)]?).isSome then (true, st)
  else
    let (res, st') := run st
    if res then
      (true, { st' with equalCache := st'.equalCache.insert (depth, v₁, v₂) () })
    else (false, st')

theorem withConvCache_sound {ζ : Sigs} {E : Env ζ} {ℓ depth : Nat}
    {v₁ v₂ : Val} {run : Store → Bool × Store} {res : Bool} {st st' : Store}
    (hE : EnvWF E) (hInv : StoreInv E ℓ st)
    (hrefl : v₁ = v₂ → ConvPost E ℓ depth v₁ v₂)
    (hrunInv : ∀ b s', run st = (b, s') → StoreInv E ℓ s')
    (hrunPost : ∀ s', run st = (true, s') → ConvPost E ℓ depth v₁ v₂)
    (h : withConvCache depth v₁ v₂ run st = (res, st')) :
    StoreInv E ℓ st' ∧ (res = true → ConvPost E ℓ depth v₁ v₂) := by
  unfold withConvCache at h
  by_cases hbeq : (v₁ == v₂) = true
  · simp only [hbeq, ↓reduceIte, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hInv, fun _ => hrefl (eq_of_beq hbeq)⟩
  · simp only [hbeq] at h
    by_cases hhit1 : (st.equalCache[(depth, v₁, v₂)]?).isSome = true
    · simp only [hhit1, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      cases hget : st.equalCache[(depth, v₁, v₂)]? with
      | none => rw [hget] at hhit1; simp at hhit1
      | some u =>
        cases u
        exact ⟨hInv, fun _ => hInv.2.2.2.2.2 depth v₁ v₂ hget⟩
    · simp only [hhit1] at h
      by_cases hhit2 : (st.equalCache[(depth, v₂, v₁)]?).isSome = true
      · simp only [hhit2, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        cases hget : st.equalCache[(depth, v₂, v₁)]? with
        | none => rw [hget] at hhit2; simp at hhit2
        | some u =>
          cases u
          exact ⟨hInv, fun _ => ConvPost.symm hE (hInv.2.2.2.2.2 depth v₂ v₁ hget)⟩
      · simp only [hhit2] at h
        cases hr : run st with
        | mk b s' =>
          rw [hr] at h; dsimp only at h
          have hs' := hrunInv b s' hr
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨hs', fun hf => by cases hf⟩
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            have hpost : ConvPost E ℓ depth v₁ v₂ := hrunPost s' hr
            exact ⟨hs'.insertEqual hpost, fun _ => hpost⟩

end Metalean.Checker.Value
