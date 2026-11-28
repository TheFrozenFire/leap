/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Value.CaseFnDenotes
import Metalean.Checker.Acceleration.LiteralTyping
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Inversion
import Metalean.Typing.InstLevel
import Metalean.Typing.Env
import Metalean.Typing.Quot
import Metalean.Typing.Structure
import Metalean.Typing.Substitution
import Metalean.Typing.Telescope
import Metalean.Metatheory.SubjectReduction
import Metalean.Metatheory.Conversion
import Metalean.Metatheory.Unique

@[expose] public section

namespace Metalean.Checker.Value

open Metalean.Checker.Fast (FLevel)

/-! ### Mutual fuel-indexed soundness invariant (internal, plain conjunction) -/

private def FuelSound {ζ : Sigs} (kE : KEnv) (ka : KAccel) (E : Env ζ) (ℓ fuel : Nat) : Prop :=
  (∀ {e : KExpr} {ρ : VEnv} {v : Val} {st st' : Store},
    StoreInv E ℓ st → evalM kE ka ℓ fuel e ρ st = some (v, st') →
    EvalPost E ℓ e ρ v ∧ StoreInv E ℓ st') ∧
  (∀ {vf va vr : Val} {st st' : Store},
    StoreInv E ℓ st → applyM kE ka ℓ fuel vf va st = some (vr, st') →
    (∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {f a : Expr ζ ℓ n},
      E[Γ] ⊢ ok → Val.Rep E Γ vf f → Val.Rep E Γ va a →
      ∃ r : Expr ζ ℓ n, Val.Rep E Γ vr r ∧
        ∀ T, E[Γ] ⊢ .app f a : T → E[Γ] ⊢ .app f a ≡ r : T) ∧ StoreInv E ℓ st') ∧
  (∀ {ud : Bool} {d : Nat} {v w : Val} {st st' : Store},
    StoreInv E ℓ st → whnfM kE ka ℓ fuel ud d v st = some (w, st') →
    WhnfPost E ℓ d v w ∧ StoreInv E ℓ st') ∧
  (∀ {d : Nat} {v vt : Val} {st st' : Store},
    StoreInv E ℓ st → inferValM kE ka ℓ fuel d v st = some (vt, st') →
    InferValPost E ℓ d v vt ∧ StoreInv E ℓ st') ∧
  (∀ {d : Nat} {e : KExpr} {ρ : VEnv} {vt : Val} {st st' : Store},
    StoreInv E ℓ st → inferOnlyM kE ka ℓ fuel d e ρ st = some (vt, st') →
    InferOnlyPost E ℓ d e ρ vt ∧ StoreInv E ℓ st') ∧
  (∀ {d : Nat} {v₁ v₂ : Val} {res : Bool} {st st' : Store},
    StoreInv E ℓ st → convM kE ka ℓ fuel d v₁ v₂ st = (res, st') →
    StoreInv E ℓ st' ∧ (res = true → ConvPost E ℓ d v₁ v₂)) ∧
  (∀ {d : Nat} {v : Val} {ke : KExpr} {st st' : Store},
    StoreInv E ℓ st → quoteM kE ka ℓ fuel d v st = some (ke, st') →
    (∀ {Γ : Ctx ζ ℓ 0 d} {e : Expr ζ ℓ d},
      E[Γ] ⊢ ok → Val.Rep E Γ v e → (∃ T, E[Γ] ⊢ e : T) →
      ∃ r : Expr ζ ℓ d, KExpr.Denotes E ℓ d ke r ∧
        ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T) ∧ StoreInv E ℓ st') ∧
  (∀ {d : Nat} {e : KExpr} {ρ : VEnv} {vt : Val} {st st' : Store},
    StoreInv E ℓ st → inferM kE ka ℓ fuel d e ρ st = some (vt, st') →
    InferPost E ℓ d e ρ vt ∧ StoreInv E ℓ st')

private theorem FuelSound.eval_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {e : KExpr} {ρ : VEnv} {v : Val} {st st' : Store}
    (hst : StoreInv E ℓ st) (h : evalM kE ka ℓ fuel e ρ st = some (v, st')) : StoreInv E ℓ st' :=
  (ih.1 hst h).2

private theorem FuelSound.eval {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {Γ : Ctx ζ ℓ 0 n} {e : KExpr} {e' : Expr ζ ℓ₀ k}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {v : Val} {st st' : Store}
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (he : KExpr.Denotes E ℓ₀ k e e')
    (hρ : EnvRep E Γ ρ ls σ) (h : evalM kE ka ℓ fuel e ρ st = some (v, st')) :
    ∃ r : Expr ζ ℓ n, Val.Rep E Γ v r ∧
      ∀ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T →
        E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ ≡ r : T :=
  (ih.1 hst h).1 hΓ he hρ

private theorem FuelSound.apply_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {vf va vr : Val} {st st' : Store}
    (hst : StoreInv E ℓ st) (h : applyM kE ka ℓ fuel vf va st = some (vr, st')) : StoreInv E ℓ st' :=
  (ih.2.1 hst h).2

private theorem FuelSound.apply {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {Γ : Ctx ζ ℓ 0 n} {vf va vr : Val} {f a : Expr ζ ℓ n}
    {st st' : Store} (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hf : Val.Rep E Γ vf f) (ha : Val.Rep E Γ va a)
    (h : applyM kE ka ℓ fuel vf va st = some (vr, st')) :
    ∃ r : Expr ζ ℓ n, Val.Rep E Γ vr r ∧
      ∀ T, E[Γ] ⊢ .app f a : T → E[Γ] ⊢ .app f a ≡ r : T :=
  (ih.2.1 hst h).1 hΓ hf ha

private theorem FuelSound.whnf_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {ud : Bool} {d : Nat} {v w : Val} {st st' : Store}
    (hst : StoreInv E ℓ st) (h : whnfM kE ka ℓ fuel ud d v st = some (w, st')) : StoreInv E ℓ st' :=
  (ih.2.2.1 hst h).2

private theorem FuelSound.whnf {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {ud : Bool} {Γ : Ctx ζ ℓ 0 n} {v w : Val} {e : Expr ζ ℓ n}
    {st st' : Store} (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (h : whnfM kE ka ℓ fuel ud n v st = some (w, st')) :
    ∃ r : Expr ζ ℓ n, Val.Rep E Γ w r ∧
      ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T :=
  (ih.2.2.1 hst h).1 hΓ hv ht

private theorem FuelSound.inferVal_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {d : Nat} {v vt : Val} {st st' : Store}
    (hst : StoreInv E ℓ st) (h : inferValM kE ka ℓ fuel d v st = some (vt, st')) : StoreInv E ℓ st' :=
  (ih.2.2.2.1 hst h).2

private theorem FuelSound.inferVal {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {Γ : Ctx ζ ℓ 0 n} {v vt : Val} {e : Expr ζ ℓ n}
    {st st' : Store} (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (h : inferValM kE ka ℓ fuel n v st = some (vt, st')) :
    ∃ T : Expr ζ ℓ n, Val.Rep E Γ vt T ∧ E[Γ] ⊢ e : T :=
  let ⟨_, hT⟩ := ht; (ih.2.2.2.1 hst h).1 hΓ hv hT

private theorem FuelSound.inferOnly_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {d : Nat} {e : KExpr} {ρ : VEnv} {vt : Val} {st st' : Store}
    (hst : StoreInv E ℓ st) (h : inferOnlyM kE ka ℓ fuel d e ρ st = some (vt, st')) : StoreInv E ℓ st' :=
  (ih.2.2.2.2.1 hst h).2

private theorem FuelSound.inferOnly {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {Γ : Ctx ζ ℓ 0 n} {e : KExpr} {e' : Expr ζ ℓ₀ k}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {vt : Val} {st st' : Store}
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok) (he : KExpr.Denotes E ℓ₀ k e e')
    (hρ : EnvRep E Γ ρ ls σ) (ht : ∃ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T)
    (h : inferOnlyM kE ka ℓ fuel n e ρ st = some (vt, st')) :
    ∃ T : Expr ζ ℓ n, Val.Rep E Γ vt T ∧ E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T :=
  let ⟨_, hT⟩ := ht; (ih.2.2.2.2.1 hst h).1 hΓ he hρ hT

private theorem FuelSound.conv_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {d : Nat} {v₁ v₂ : Val} {res : Bool} {st st' : Store}
    (hst : StoreInv E ℓ st) (h : convM kE ka ℓ fuel d v₁ v₂ st = (res, st')) : StoreInv E ℓ st' :=
  (ih.2.2.2.2.2.1 hst h).1

private theorem FuelSound.conv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {Γ : Ctx ζ ℓ 0 n} {v₁ v₂ : Val} {e₁ e₂ T₁ T₂ : Expr ζ ℓ n}
    {st st' : Store} (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hv₁ : Val.Rep E Γ v₁ e₁) (hv₂ : Val.Rep E Γ v₂ e₂)
    (ht₁ : E[Γ] ⊢ e₁ : T₁) (ht₂ : E[Γ] ⊢ e₂ : T₂)
    (h : convM kE ka ℓ fuel n v₁ v₂ st = (true, st')) :
    E[Γ] ⊢ e₁ ≡ e₂ : T₁ :=
  (ih.2.2.2.2.2.1 hst h).2 rfl hΓ hv₁ hv₂ ht₁ ht₂

private theorem FuelSound.quote_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {d : Nat} {v : Val} {ke : KExpr} {st st' : Store}
    (hst : StoreInv E ℓ st) (h : quoteM kE ka ℓ fuel d v st = some (ke, st')) : StoreInv E ℓ st' :=
  (ih.2.2.2.2.2.2.1 hst h).2

private theorem FuelSound.quote {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {Γ : Ctx ζ ℓ 0 n} {v : Val} {e : Expr ζ ℓ n} {ke : KExpr}
    {st st' : Store} (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (h : quoteM kE ka ℓ fuel n v st = some (ke, st')) :
    ∃ r : Expr ζ ℓ n, KExpr.Denotes E ℓ n ke r ∧
      ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T :=
  (ih.2.2.2.2.2.2.1 hst h).1 hΓ hv ht

private theorem FuelSound.infer_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {d : Nat} {e : KExpr} {ρ : VEnv} {vt : Val} {st st' : Store}
    (hst : StoreInv E ℓ st) (h : inferM kE ka ℓ fuel d e ρ st = some (vt, st')) : StoreInv E ℓ st' :=
  (ih.2.2.2.2.2.2.2 hst h).2

private theorem FuelSound.infer {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    (ih : FuelSound kE ka E ℓ fuel) {Γ : Ctx ζ ℓ 0 n} {e : KExpr}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {vt : Val} {st st' : Store}
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hρ : EnvRep E Γ ρ ls σ) (hσ : EnvTyped E Γ σ)
    (hℓ : ℓ₀ = ℓ) (hls : ∀ j : Fin ℓ₀, (⟦ls j⟧ : Level ℓ) = Level.param (j.cast hℓ))
    (hsurj : ∃ τ : Ren n k, ∀ j : Var n, σ (τ j) = .var j)
    (h : inferM kE ka ℓ fuel n e ρ st = some (vt, st')) :
    ∃ (e' : Expr ζ ℓ₀ k) (T : Expr ζ ℓ n),
      KExpr.Denotes E ℓ₀ k e e' ∧ Val.Rep E Γ vt T ∧
      E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T :=
  (ih.2.2.2.2.2.2.2 hst h).1 hΓ hρ hσ hℓ hls hsurj

private theorem FuelSound.eval_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (e : KExpr) (ρ : VEnv) :
    StorePres (StoreInv E ℓ) (evalM kE ka ℓ fuel e ρ) := ⟨fun _ _ _ hi h => ih.eval_inv hi h⟩

private theorem FuelSound.apply_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (vf va : Val) :
    StorePres (StoreInv E ℓ) (applyM kE ka ℓ fuel vf va) := ⟨fun _ _ _ hi h => ih.apply_inv hi h⟩

private theorem FuelSound.whnf_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (ud : Bool) (d : Nat) (v : Val) :
    StorePres (StoreInv E ℓ) (whnfM kE ka ℓ fuel ud d v) := ⟨fun _ _ _ hi h => ih.whnf_inv hi h⟩

private theorem FuelSound.inferVal_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (d : Nat) (v : Val) :
    StorePres (StoreInv E ℓ) (inferValM kE ka ℓ fuel d v) := ⟨fun _ _ _ hi h => ih.inferVal_inv hi h⟩

private theorem FuelSound.inferOnly_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (d : Nat) (e : KExpr) (ρ : VEnv) :
    StorePres (StoreInv E ℓ) (inferOnlyM kE ka ℓ fuel d e ρ) := ⟨fun _ _ _ hi h => ih.inferOnly_inv hi h⟩

private theorem FuelSound.conv_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (d : Nat) (v₁ v₂ : Val) :
    ConvPres (StoreInv E ℓ) (convM kE ka ℓ fuel d v₁ v₂) := ⟨fun _ _ _ hi h => ih.conv_inv hi h⟩

private theorem FuelSound.quote_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (d : Nat) (v : Val) :
    StorePres (StoreInv E ℓ) (quoteM kE ka ℓ fuel d v) := ⟨fun _ _ _ hi h => ih.quote_inv hi h⟩

private theorem FuelSound.infer_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (ih : FuelSound kE ka E ℓ fuel) (d : Nat) (e : KExpr) (ρ : VEnv) :
    StorePres (StoreInv E ℓ) (inferM kE ka ℓ fuel d e ρ) := ⟨fun _ _ _ hi h => ih.infer_inv hi h⟩

/-- Compositional tactic solving `StorePres` / `ConvPres` goals built from `StoreM` combinators,
pure `if`/`match`, and supplied leaf preservation rules. -/
local macro "store_pres_core" extra:tactic : tactic => `(tactic| (
  repeat' (
    first
    | assumption
    | exact StorePres.pure _
    | exact StorePres.pure_val _
    | exact StorePres.fail
    | exact StorePres.none
    | exact StorePres.guard _
    | exact StorePres.ofOption _
    | exact ConvPres.pure _
    | $extra:tactic
    | apply StorePres.bind
    | apply StorePres.guardConv
    | apply StorePres.mapMStore
    | apply StorePres.foldlMStore
    | apply StorePres.foldrSpineMStore
    | apply StorePres.checkTeleStore
    | apply StorePres.matchStore
    | apply StorePres.matchStorePure
    | apply StorePres.matchStoreNone
    | apply StorePres.matchConv
    | apply StorePres.matchConvProjPure
    | apply StorePres.matchConvProj
    | apply StorePres.ite
    | apply ConvPres.all2ArrStore
    | apply ConvPres.all2ListStore
    | apply ConvPres.matchStore
    | apply ConvPres.matchStoreNone
    | apply ConvPres.matchConv
    | apply ConvPres.matchConvProjFalse
    | apply ConvPres.matchConvProj
    | apply ConvPres.ite
    | intro _
    | split
    | dsimp only)))

local macro "store_pres" ih:ident : tactic => `(tactic|
  store_pres_core (first
    | exact ($ih).eval_pres _ _
    | exact ($ih).apply_pres _ _
    | exact ($ih).whnf_pres _ _ _
    | exact ($ih).inferVal_pres _ _
    | exact ($ih).inferOnly_pres _ _ _
    | exact ($ih).conv_pres _ _ _
    | exact ($ih).quote_pres _ _
    | exact ($ih).infer_pres _ _ _))

/-! ### Reusable Soundness Helpers -/

private theorem typeEq_sort_right {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {A B : Expr ζ ℓ n} {u : Level ℓ}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hAB : E[Γ] ⊢ A ≡ B typ) (hB : E[Γ] ⊢ B : .sort u) :
    E[Γ] ⊢ A ≡ B : .sort u := by
  have ⟨w, hw⟩ := hAB.sort_uniq hE hΓ
  have hu : w = u := (Defeq.uniqTy hE hΓ hw.right hB).sort_inj hE hΓ
  subst hu
  exact hw

private theorem typeEq_sort_left {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {A B : Expr ζ ℓ n} {u : Level ℓ}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hAB : E[Γ] ⊢ A ≡ B typ) (hA : E[Γ] ⊢ A : .sort u) :
    E[Γ] ⊢ A ≡ B : .sort u := by
  have ⟨w, hw⟩ := hAB.sort_uniq hE hΓ
  have hu : w = u := (Defeq.uniqTy hE hΓ hw.left hA).sort_inj hE hΓ
  subst hu
  exact hw

private theorem typeEq_inst_congr {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {A : Expr ζ ℓ n} {C B : Expr ζ ℓ (n + 1)} {a : Expr ζ ℓ n}
    (hCB : E[Γ.snoc A] ⊢ C ≡ B typ) (ha : E[Γ] ⊢ a : A) :
    E[Γ] ⊢ C.inst a ≡ B.inst a typ := by
  induction hCB using Relation.TransGen.trans_induction_on with
  | single h => obtain ⟨u, hu⟩ := h; exact .ofDefEq (hu.inst_congr₂ ha)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem applySpine_head_typed {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {h : Expr ζ ℓ n} {sp : List (Expr ζ ℓ n)} {T : Expr ζ ℓ n}
    (ht : E[Γ] ⊢ applySpine h sp : T) : ∃ Th, E[Γ] ⊢ h : Th := by
  induction sp generalizing T with
  | nil => exact ⟨T, ht⟩
  | cons a sp ih =>
    have ⟨_, _, hf, _, _⟩ := Defeq.app_inv ht
    exact ih hf

private theorem apps_congr_defeq {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n}
    {f₁ f₂ t : Expr ζ ℓ n} {as₁ as₂ : Fin m → Expr ζ ℓ n}
    (_hE : EnvWF E) (_hΓ : E[Γ] ⊢ ok)
    (hf : ∀ {T}, E[Γ] ⊢ f₁ : T → E[Γ] ⊢ f₁ ≡ f₂ : T)
    (ha : ∀ (i : Fin m) {T}, E[Γ] ⊢ as₁ i : T → E[Γ] ⊢ as₁ i ≡ as₂ i : T)
    (ht : E[Γ] ⊢ f₁.apps as₁ : t) :
    E[Γ] ⊢ f₁.apps as₁ ≡ f₂.apps as₂ : t := by
  induction m generalizing t with
  | zero => exact hf ht
  | succ m ih =>
    rw [Expr.apps_last] at ht
    rw [Expr.apps_last, Expr.apps_last]
    have ⟨_, _, hft, hat, hres⟩ := Defeq.app_inv ht
    have ⟨_, hπ⟩ := hft.regular
    have ⟨⟨_, ht₁⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
    have hf' := ih (fun i {_} h => ha i.castSucc h) hft
    have ha' := ha (Fin.last m) hat
    exact hres.symm.conv (.appDF ht₁ ht' hf' ha' (ht'.inst_congr ha'))

private theorem eval_array_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n}
    {ks : Array KExpr} {es : Fin m → Expr ζ ℓ₀ k} {vs : Array Val} {st st' : Store}
    (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hsz : ks.size = m)
    (hden : ∀ i : Fin m, KExpr.Denotes E ℓ₀ k (ks[i.val]'(hsz.symm ▸ i.isLt)) (es i))
    (hρ : EnvRep E Γ ρ ls σ)
    (hmap : mapMStore (evalM kE ka ℓ fuel · ρ) ks st = some (vs, st')) :
    vs.size = m ∧ StoreInv E ℓ st' ∧
      ∃ rs : Fin m → Expr ζ ℓ n,
        (∀ i : Fin m, Val.Rep E Γ (vs[i.val]'(by have := (mapMStore_eq_some hst (fun _ _ _ _ h1 h => ih.eval_inv h1 h) hmap).2.1; omega)) (rs i)) ∧
        ∀ i : Fin m, ∀ T,
          E[Γ] ⊢ ((es i).instL fun j => ⟦ls j⟧).subst σ : T →
          E[Γ] ⊢ ((es i).instL fun j => ⟦ls j⟧).subst σ ≡ rs i : T := by
  obtain ⟨hst', hvsz, hget⟩ := mapMStore_eq_some hst (fun _ _ _ _ h1 h => ih.eval_inv h1 h) hmap
  have hsz' : vs.size = m := hvsz.trans hsz
  have hall : ∀ i : Fin m,
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ (vs[i.val]'(hsz'.symm ▸ i.isLt)) r ∧
        ∀ T, E[Γ] ⊢ ((es i).instL fun j => ⟦ls j⟧).subst σ : T →
          E[Γ] ⊢ ((es i).instL fun j => ⟦ls j⟧).subst σ ≡ r : T := fun i => by
    obtain ⟨s₁, _, hs₁, _, hev⟩ := hget i.val (hsz.symm ▸ i.isLt) (hsz'.symm ▸ i.isLt)
    exact ih.eval hs₁ hΓ (hden i) hρ hev
  choose rs hrs hdef using hall
  exact ⟨hsz', hst', rs, hrs, hdef⟩

private theorem foldrSpineM_apply_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {v₀ vr : Val} {e₀ : Expr ζ ℓ n}
    {vsp : List Val} {sp' : List (Expr ζ ℓ n)} {st st' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hv₀ : Val.Rep E Γ v₀ e₀)
    (hlen : vsp.length = sp'.length)
    (hsp : ∀ (i : Nat) (h : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h)))
    (hfold : foldrSpineMStore (applyM kE ka ℓ fuel) v₀ vsp st = some (vr, st')) :
    StoreInv E ℓ st' ∧
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ vr r ∧
        ∀ T, E[Γ] ⊢ applySpine e₀ sp' : T → E[Γ] ⊢ applySpine e₀ sp' ≡ r : T := by
  induction vsp generalizing sp' vr st' with
  | nil =>
    cases sp' with
    | nil =>
      simp only [foldrSpineMStore, Option.some.injEq, Prod.mk.injEq] at hfold
      obtain ⟨rfl, rfl⟩ := hfold
      exact ⟨hst, e₀, hv₀, fun _ ht => ht⟩
    | cons _ _ => simp at hlen
  | cons va vsp ihsp =>
    cases sp' with
    | nil => simp at hlen
    | cons a sp' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      unfold foldrSpineMStore at hfold
      cases hf : foldrSpineMStore (applyM kE ka ℓ fuel) v₀ vsp st with
      | none => rw [hf] at hfold; cases hfold
      | some p =>
        rw [hf] at hfold
        obtain ⟨hst₁, rmid, hrmid, hdefmid⟩ := ihsp hlen
          (fun i hi => hsp (i + 1) (Nat.succ_lt_succ hi)) hf
        have hva : Val.Rep E Γ va a := hsp 0 (Nat.zero_lt_succ _)
        have hst' := ih.apply_inv hst₁ hfold
        obtain ⟨r, hr, hdefr⟩ := ih.apply hst₁ hΓ hrmid hva hfold
        refine ⟨hst', r, hr, fun T ht => ?_⟩
        simp only [applySpine_cons] at ht ⊢
        have h1 : E[Γ] ⊢ .app (applySpine e₀ sp') a ≡ .app rmid a : T :=
          (Frame.app a).plug_defeq hE hΓ (fun h => hdefmid _ h) ht
        exact h1.trans (hdefr T h1.right)

private theorem array_foldlM_apply_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {v₀ vr : Val} {e₀ : Expr ζ ℓ n}
    {xs : Array Val} {es : Fin m → Expr ζ ℓ n} {st st' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hv₀ : Val.Rep E Γ v₀ e₀)
    (hsz : xs.size = m)
    (hxs : ∀ i : Fin m, Val.Rep E Γ (xs[i.val]'(hsz.symm ▸ i.isLt)) (es i))
    (hfold : foldlMStore (applyM kE ka ℓ fuel) v₀ xs st = some (vr, st')) :
    StoreInv E ℓ st' ∧
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ vr r ∧
        ∀ T, E[Γ] ⊢ e₀.apps es : T → E[Γ] ⊢ e₀.apps es ≡ r : T := by
  obtain ⟨hst', steps, sts, h0, _, hlast, _, hsts, hstep⟩ :=
    foldlMStore_eq_some hst (fun _ _ _ _ _ h1 h => ih.apply_inv h1 h) hfold
  suffices hgo : ∀ (k : Nat) (hk : k ≤ m),
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ (steps ⟨k, by omega⟩) r ∧
        ∀ T, E[Γ] ⊢ e₀.apps (fun i : Fin k => es ⟨i.val, by omega⟩) : T →
          E[Γ] ⊢ e₀.apps (fun i : Fin k => es ⟨i.val, by omega⟩) ≡ r : T by
    obtain ⟨r, hr, hdef⟩ := hgo m (Nat.le_refl m)
    have hfin : (⟨m, by omega⟩ : Fin (xs.size + 1)) = Fin.last xs.size := Fin.ext (by simp [hsz])
    rw [hfin, hlast] at hr
    refine ⟨hst', r, hr, fun T ht => ?_⟩
    simpa [Fin.eta] using hdef T (by simpa [Fin.eta] using ht)
  intro k
  induction k with
  | zero =>
    intro _
    have hfin : (⟨0, by omega⟩ : Fin (xs.size + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext rfl
    rw [hfin, h0]
    exact ⟨e₀, hv₀, fun _ ht => by simpa [Expr.apps] using ht⟩
  | succ k ihk =>
    intro hk
    obtain ⟨rmid, hrmid, hdefmid⟩ := ihk (by omega)
    have hst_k := hstep ⟨k, by omega⟩
    have hcast : (⟨k, by omega⟩ : Fin xs.size).castSucc = ⟨k, by omega⟩ := Fin.ext rfl
    have hsucc : (⟨k, by omega⟩ : Fin xs.size).succ = ⟨k + 1, by omega⟩ := Fin.ext rfl
    rw [hcast, hsucc] at hst_k
    obtain ⟨r, hr, hdefr⟩ := ih.apply (hsts ⟨k, by omega⟩) hΓ hrmid (hxs ⟨k, by omega⟩) hst_k
    refine ⟨r, hr, fun T ht => ?_⟩
    rw [Expr.apps_last] at ht ⊢
    have h1 : E[Γ] ⊢ .app (e₀.apps fun i : Fin k => es ⟨i.val, by omega⟩) (es ⟨k, by omega⟩) ≡
        .app rmid (es ⟨k, by omega⟩) : T :=
      (Frame.app (es ⟨k, by omega⟩)).plug_defeq hE hΓ (fun h => hdefmid _ h) ht
    exact h1.trans (hdefr T h1.right)

private theorem convProofIrrelM_pres {Inv : Store → Prop} {ℓ : Nat}
    {inferValFn whnfFn : Val → StoreM Val} {convFn : Val → Val → Store → Bool × Store}
    (hinf : ∀ v, StorePres Inv (inferValFn v))
    (hwhnf : ∀ v, StorePres Inv (whnfFn v))
    (hconv : ∀ v₁ v₂, ConvPres Inv (convFn v₁ v₂))
    (w₁ w₂ : Val) : ConvPres Inv (convProofIrrelM ℓ inferValFn whnfFn convFn w₁ w₂) := by
  refine ⟨fun b st st' hst h => ?_⟩
  unfold convProofIrrelM at h
  cases h1 : inferValFn w₁ st with
  | none => rw [h1] at h; cases h; exact hst
  | some p1 =>
    rw [h1] at h; dsimp only at h
    have hs1 := (hinf w₁).pres p1.1 st p1.2 hst h1
    cases h2 : inferValFn p1.1 p1.2 with
    | none => rw [h2] at h; cases h; exact hs1
    | some p2 =>
      rw [h2] at h; dsimp only at h
      have hs2 := (hinf p1.1).pres p2.1 p1.2 p2.2 hs1 h2
      cases h3 : whnfFn p2.1 p2.2 with
      | none => rw [h3] at h; cases h; exact hs2
      | some p3 =>
        rcases p3 with ⟨v3, s3⟩
        rw [h3] at h
        have hs3 := (hwhnf p2.1).pres v3 p2.2 s3 hs2 h3
        cases v3 with
        | sort u₁ =>
          dsimp only at h
          by_cases hu : kLevelEq ℓ u₁ .zero = true
          · simp only [hu, ↓reduceIte] at h
            cases h4 : inferValFn w₂ s3 with
            | none => rw [h4] at h; cases h; exact hs3
            | some p4 =>
              rw [h4] at h
              exact (hconv p1.1 p4.1).pres b p4.2 st' ((hinf w₂).pres p4.1 s3 p4.2 hs3 h4) h
          · simp only [hu] at h; cases h; exact hs3
        | _ => cases h; exact hs3

private theorem convHeadEqM_pres {Inv : Store → Prop} {ℓ : Nat}
    {convFn : Val → Val → Store → Bool × Store}
    (hconv : ∀ v₁ v₂, ConvPres Inv (convFn v₁ v₂))
    (w₁ w₂ : Val) : ConvPres Inv (convHeadEqM ℓ convFn w₁ w₂) := by
  have hall : ∀ xs ys, ConvPres Inv (all2ArrStore convFn xs ys) := fun _ _ => ConvPres.all2ArrStore hconv
  unfold convHeadEqM convHeadOnlyM
  cases w₁ <;> cases w₂ <;> try exact ConvPres.pure false
  rename_i h₁ sp₁ h₂ sp₂
  refine ConvPres.matchConv ?_ (ConvPres.all2ListStore hconv) (ConvPres.pure false)
  refine ⟨fun b st st' hst h => ?_⟩
  cases h₁ <;> cases h₂ <;> dsimp only at h
  all_goals repeat' (split at h)
  all_goals
    first
    | (cases h; repeat' first
        | assumption
        | apply (hconv _ _).pres _ _ _ _ rfl
        | apply (hall _ _).pres _ _ _ _ rfl)
    | (apply (hconv _ _).pres b _ st' _ h
       repeat' first | assumption | apply (hconv _ _).pres _ _ _ _ rfl | apply (hall _ _).pres _ _ _ _ rfl)
    | (apply (hall _ _).pres b _ st' _ h
       repeat' first | assumption | apply (hall _ _).pres _ _ _ _ rfl)

private theorem convWildcardM_pres {Inv : Store → Prop} {kE : KEnv} {ℓ : Nat}
    {evalFn : KExpr → VEnv → StoreM Val} {applyFn : Val → Val → StoreM Val}
    {whnfFn inferValFn : Val → StoreM Val} {convFn : Val → Val → Store → Bool × Store}
    (heval : ∀ e ρ, StorePres Inv (evalFn e ρ))
    (happly : ∀ f a, StorePres Inv (applyFn f a))
    (hwhnf : ∀ v, StorePres Inv (whnfFn v))
    (hinf : ∀ v, StorePres Inv (inferValFn v))
    (hconv : ∀ v₁ v₂, ConvPres Inv (convFn v₁ v₂))
    (w₁ w₂ : Val) : ConvPres Inv (convWildcardM kE ℓ evalFn applyFn whnfFn inferValFn convFn w₁ w₂) := by
  have hunfold : ∀ (val : KExpr) (fls : Array FLevel) (sp : List Val) (f : Val → Store → Bool × Store),
      (∀ w, ConvPres Inv (f w)) →
      ∀ b st st', Inv st →
      (match evalFn val (VEnv.mk fls []) st with
        | some (vb, s₁) => match foldrSpineMStore applyFn vb sp s₁ with
          | some (w', s₂) => f w' s₂
          | none => (false, s₁)
        | none => (false, st)) = (b, st') → Inv st' := by
    intro val fls sp f hf b st st' hst h
    cases h1 : evalFn val (VEnv.mk fls []) st with
    | none => rw [h1] at h; cases h; exact hst
    | some p1 =>
      rw [h1] at h; dsimp only at h
      have hs1 := (heval _ _).pres p1.1 st p1.2 hst h1
      cases h2 : foldrSpineMStore applyFn p1.1 sp p1.2 with
      | none => rw [h2] at h; cases h; exact hs1
      | some p2 =>
        rw [h2] at h; dsimp only at h
        have hs2 := (StorePres.foldrSpineMStore happly).pres p2.1 p1.2 p2.2 hs1 h2
        exact (hf p2.1).pres b p2.2 st' hs2 h
  refine ⟨fun b st st' hst h => ?_⟩
  unfold convWildcardM at h
  cases hdef₁ : getDefInfo kE w₁ with
  | none =>
    cases hdef₂ : getDefInfo kE w₂ with
    | none =>
      rw [hdef₁, hdef₂] at h; dsimp only at h
      cases hhd : convHeadEqM ℓ convFn w₁ w₂ st with | mk hEq s1 =>
        rw [hhd] at h; dsimp only at h
        have hs1 := (convHeadEqM_pres hconv w₁ w₂).pres hEq st s1 hst hhd
        cases hEq; swap; · cases h; exact hs1
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hstruct : (match inferValFn w₁ s1 with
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
          | none => (false, s1)) = (b, st') → Inv st' := by
          intro hs_eq
          cases h1 : inferValFn w₁ s1 with
          | none => rw [h1] at hs_eq; cases hs_eq; exact hs1
          | some p1 =>
            rw [h1] at hs_eq; dsimp only at hs_eq
            have hs2 := (hinf w₁).pres p1.1 s1 p1.2 hs1 h1
            cases h2 : inferValFn w₂ p1.2 with
            | none => rw [h2] at hs_eq; cases hs_eq; exact hs2
            | some p2 =>
              rw [h2] at hs_eq; dsimp only at hs_eq
              have hs3 := (hinf w₂).pres p2.1 p1.2 p2.2 hs2 h2
              cases hw : whnfFn p1.1 p2.2 with
              | none => rw [hw] at hs_eq; cases hs_eq; exact hs3
              | some p3 =>
                rcases p3 with ⟨v3, s3⟩
                rw [hw] at hs_eq
                have hs4 := (hwhnf p1.1).pres v3 p2.2 s3 hs3 hw
                cases v3 with
                | neutral hh sp =>
                  cases hh with
                  | ind pos s fls vps _ =>
                    cases sp with
                    | nil =>
                      dsimp only at hs_eq
                      repeat' (split at hs_eq)
                      all_goals first
                        | (cases hs_eq; first | exact hs4 | exact (hconv _ _).pres _ _ _ hs4 rfl)
                        | exact (ConvPres.all2ArrStore hconv).pres b _ st' ((hconv _ _).pres _ _ _ hs4 rfl) hs_eq
                    | cons _ _ => cases hs_eq; exact hs4
                  | _ => cases hs_eq; exact hs4
                | _ => cases hs_eq; exact hs4
        split at h
        · split at h
          · exact (hconv _ _).pres b s1 st' hs1 h
          · cases h; exact hs1
        · split at h
          · exact (hconv _ _).pres b s1 st' hs1 h
          · cases h; exact hs1
        · cases h; exact hs1
        · exact hunfold _ #[] _ (fun w₁' => convFn w₁' w₂) (fun w₁' => hconv w₁' w₂) b s1 st' hs1 h
        · exact hunfold _ #[] _ (fun w₂' => convFn w₁ w₂') (fun w₂' => hconv w₁ w₂') b s1 st' hs1 h
        · exact hstruct h
    | some info₂ =>
      rcases info₂ with ⟨_, fls₂, val₂, _, sp₂⟩
      rw [hdef₁, hdef₂] at h; dsimp only at h
      exact hunfold val₂ fls₂ sp₂ (fun w₂' => convFn w₁ w₂') (fun w₂' => hconv w₁ w₂') b st st' hst h
  | some info₁ =>
    rcases info₁ with ⟨pos₁, fls₁, val₁, h₁, sp₁⟩
    cases hdef₂ : getDefInfo kE w₂ with
    | none =>
      rw [hdef₁, hdef₂] at h; dsimp only at h
      exact hunfold val₁ fls₁ sp₁ (fun w₁' => convFn w₁' w₂) (fun w₁' => hconv w₁' w₂) b st st' hst h
    | some info₂ =>
      rcases info₂ with ⟨pos₂, fls₂, val₂, h₂, sp₂⟩
      rw [hdef₁, hdef₂] at h; dsimp only at h
      cases hsame : (if (pos₁ == pos₂ && kLevelsEq ℓ fls₁ fls₂) = true then
          all2ListStore convFn sp₁ sp₂ st else (false, st)) with | mk sameOk s0 =>
        rw [hsame] at h; dsimp only at h
        have hs0 : Inv s0 := by
          split at hsame
          · exact (ConvPres.all2ListStore hconv).pres sameOk st s0 hst hsame
          · cases hsame; exact hst
        cases sameOk; swap; · cases h; exact hs0
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · exact hunfold val₁ fls₁ sp₁ (fun w₁' => convFn w₁' w₂) (fun w₁' => hconv w₁' w₂) b s0 st' hs0 h
        · split at h
          · exact hunfold val₂ fls₂ sp₂ (fun w₂' => convFn w₁ w₂') (fun w₂' => hconv w₁ w₂') b s0 st' hs0 h
          · exact hunfold val₁ fls₁ sp₁ _ (fun w₁' => ⟨fun b' sA sB hsA hB =>
              hunfold val₂ fls₂ sp₂ (fun w₂' => convFn w₁' w₂') (fun w₂' => hconv w₁' w₂') b' sA sB hsA hB⟩) b s0 st' hs0 h

private theorem envRep_inst_levels {ℓ ℓ₀ m : Nat}
    {fls : Array FLevel} {rls : Fin m → RawLevel ℓ₀}
    {ls : Fin ℓ₀ → RawLevel ℓ} {ρls : Array FLevel}
    (hls : fls.size = m)
    (hdls : ∀ j : Fin m, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hρls : ρls.size = ℓ₀)
    (hdρls : ∀ j : Fin ℓ₀, FLevel.Denotes (ρls[j.val]'(hρls.symm ▸ j.isLt)) (ls j)) :
    ∀ j : Fin m,
      FLevel.Denotes ((fls.map (·.inst ρls))[j.val]'(by simp [hls])) ((rls j).inst ls) := by
  intro j
  simp only [Array.getElem_map]
  exact (hdls j).inst hρls hdρls

private theorem level_inst_mk {ℓ ℓ₀ : Nat} (ls : Fin ℓ₀ → RawLevel ℓ) (rl : RawLevel ℓ₀) :
    Level.inst (fun j => (⟦ls j⟧ : Level ℓ)) (⟦rl⟧ : Level ℓ₀) = ⟦rl.inst ls⟧ :=
  (Level.mk_inst ls rl).symm

private theorem level_mk_inst_fn {ℓ ℓ₀ m : Nat} (rls : Fin m → RawLevel ℓ₀)
    (ls : Fin ℓ₀ → RawLevel ℓ) :
    (fun j : Fin m => Level.inst (fun i => (⟦ls i⟧ : Level ℓ)) (⟦rls j⟧ : Level ℓ₀)) =
      (fun j : Fin m => (⟦(rls j).inst ls⟧ : Level ℓ)) := by
  funext j
  exact (Level.mk_inst ls (rls j)).symm

private theorem expr_apps_zero_eq {ζ : Sigs} {ℓ n k : Nat} (hk : k = 0)
    (e : Expr ζ ℓ n) (args : Fin k → Expr ζ ℓ n) : e.apps args = e := by
  subst hk; rfl

private theorem ctors_congr_sort {ι : IndSig} {s₁ s₂ : Fin ι.nsorts} (hs : s₁ = s₂)
    {c₁ : Fin (ι.nctors s₁)} {c₂ : Fin (ι.nctors s₂)} (hc : c₁.val = c₂.val) :
    ι.ctors s₁ c₁ = ι.ctors s₂ c₂ := by
  subst hs; congr 1; exact Fin.ext hc

private theorem isStructure_congr_sort {ζ : Sigs} {ι : IndSig} {I : Inductive ζ ι}
    {s₁ s₂ : Fin ι.nsorts} (hs : s₁ = s₂)
    {c₁ : Fin (ι.nctors s₁)} {c₂ : Fin (ι.nctors s₂)} (hc : c₁.val = c₂.val)
    (hst : I.IsStructure s₁ c₁) : I.IsStructure s₂ c₂ := by
  subst hs; obtain rfl : c₁ = c₂ := Fin.ext hc; exact hst

private theorem projTerm_congr_sort {ζ : Sigs} {ℓ n : Nat} {ι : IndSig}
    {E : Env ζ} {η : Head ζ (.inductive ι)}
    {s₁ s₂ : Fin ι.nsorts} (hs : s₁ = s₂)
    {c₁ : Fin (ι.nctors s₁)} {c₂ : Fin (ι.nctors s₂)} (hc : c₁.val = c₂.val)
    (hst : (E.get η).block.IsStructure s₁ c₁)
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {f₁ : Fin (ι.ctors s₁ c₁).nfields} {f₂ : Fin (ι.ctors s₂ c₂).nfields}
    (hf : f₁.val = f₂.val) (maj : Expr ζ ℓ n) :
    hst.projTerm η ls ps f₁ maj =
      (isStructure_congr_sort hs hc hst).projTerm η ls ps f₂ maj := by
  subst hs; obtain rfl : c₁ = c₂ := Fin.ext hc; obtain rfl : f₁ = f₂ := Fin.ext hf; rfl

private theorem fin_val_eq_of_heq {a b : Nat} {x : Fin a} {y : Fin b} (hab : a = b) (h : x ≍ y) :
    x.val = y.val := by
  subst hab; cases eq_of_heq h; rfl

private def exprCast {ζ : Sigs} {ℓ k₁ k₂ : Nat} (h : k₁ = k₂) (e : Expr ζ ℓ k₁) : Expr ζ ℓ k₂ :=
  h ▸ e

private def ctxCast {ζ : Sigs} {ℓ a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (Δ : Ctx ζ ℓ a₁ b₁) : Ctx ζ ℓ a₂ b₂ :=
  ha ▸ hb ▸ Δ

private theorem exprCast_heq {ζ : Sigs} {ℓ k₁ k₂ : Nat} (h : k₁ = k₂) (e : Expr ζ ℓ k₁) :
    exprCast h e ≍ e := by subst h; rfl

private theorem ctxCast_heq {ζ : Sigs} {ℓ a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (Δ : Ctx ζ ℓ a₁ b₁) : ctxCast ha hb Δ ≍ Δ := by subst ha; subst hb; rfl

private theorem exprCast_instL_heq {ζ : Sigs} {ℓ ℓ' k₁ k₂ : Nat} (h : k₁ = k₂)
    (ls : Param ℓ → Level ℓ') (e : Expr ζ ℓ k₁) :
    (exprCast h e).instL ls ≍ e.instL ls := by subst h; rfl

private theorem ctxCast_instL_heq {ζ : Sigs} {ℓ ℓ' a₁ a₂ b₁ b₂ : Nat} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (ls : Param ℓ → Level ℓ') (Δ : Ctx ζ ℓ a₁ b₁) :
    (ctxCast ha hb Δ){ls} ≍ Δ{ls} := by subst ha; subst hb; rfl

private theorem tele_le {α : Nat → Type _} {a b : Nat} (Δ : Tele α a b) : a ≤ b := by
  induction Δ with
  | nil => exact Nat.le_refl _
  | snoc _ _ ih => exact Nat.le_succ_of_le ih

private theorem tele_eq_nil {α : Nat → Type _} {a : Nat} (Δ : Tele α a a) : Δ = .nil := by
  generalize hb : a = b at Δ
  cases Δ with
  | nil => rfl
  | snoc Δ' _ => exact absurd (tele_le Δ') (by omega)

private theorem recField_iotaIH_zero {ζ : Sigs} {ℓ n nfields arity : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {target : ι.SortIdx}
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : ι.SortIdx → Expr ζ ℓ n}
    {mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n}
    {σ : Subst ζ ℓ (ι.nparams + nfields) n} {r : Expr ζ ℓ n}
    (rf : RecField ζ ι nfields arity target) (har0 : arity = 0)
    (hk : ι.nparams + nfields + arity = ι.nparams + nfields) :
    rf.iotaIH η ls l ps ms mins σ r =
      .recr η target ls l ps ms mins
        (fun i => ((exprCast hk ((rf.indices i).instSelf η)).instL ls).subst σ) r := by
  subst har0
  cases rf with | mk tele indices _ =>
  have hnil : tele = .nil := tele_eq_nil tele
  subst hnil
  unfold RecField.iotaIH RecField.instantiatedTelescope RecField.instantiatedIndices
  simp only [Ctx.lam, Tele.foldr, Expr.applyBound, Expr.wkN, Subst.liftN, exprCast, Ctx.substN]
  rfl

private theorem auxCtor_iotaIH_zero {ζ : Sigs} {ℓ n : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {a : Fin ι.nnested} {c : Fin (ι.auxNctors a)}
    {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : ι.SortIdx → Expr ζ ℓ n}
    {mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n}
    {fds : Fin (ι.auxCtors a c).ctorNfields → Expr ζ ℓ n}
    {recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr ζ ℓ n}
    (ac : AuxCtor ζ ι a (ι.auxCtors a c)) (r : Fin (ι.auxCtors a c).nIhs)
    (har0 : (ι.auxCtors a c).ihArity r = 0)
    {k' : Nat} (hk : ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields + (ι.auxCtors a c).ihArity r = k')
    {σ' : Subst ζ ℓ k' n} (hσ : Fin.append (Fin.append ps fds) recFds ≍ σ') :
    ac.iotaIH η ls l ps ms mins fds recFds r =
      .recr η ((ι.auxCtors a c).ihTarget r) ls l ps ms mins
        (fun i => ((exprCast hk ((ac.ihIndices r i).instSelf η)).instL ls).subst σ')
        (Fin.append fds recFds ((ι.auxCtors a c).ihFieldPos r)) := by
  cases ac with | mk ihTele ihIndices h1 h2 =>
  unfold AuxCtor.iotaIH AuxCtor.instantiatedIhTele AuxCtor.instantiatedIhIndices
  dsimp only
  clear h1 h2
  generalize hΔ : ihTele r = Δ
  generalize hi : ihIndices r = inds
  clear hΔ hi ihTele ihIndices
  generalize (ι.auxCtors a c).ihArity r = ar at Δ inds har0 hk
  subst har0
  have hnil : Δ = .nil := tele_eq_nil Δ
  subst hnil
  simp only [Ctx.lam, Tele.foldr, Expr.applyBound, Expr.wkN, Subst.liftN, Ctx.substN]
  congr 1; funext i
  exact eq_of_heq (congr(Expr.subst (m := $hk) $hσ $((exprCast_instL_heq hk ls ((inds i).instSelf η)).symm)))

/-! ### Accelerated literal, binary-op, and spine helpers -/

private theorem natLitExpand1_rep {ζ : Sigs} {E : Env ζ} {ℓ n natPos : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ηNat : Head ζ (.inductive Nat.sig)}
    (hlu : ζ.lookup natPos = some ⟨.inductive Nat.sig, ηNat⟩) :
    ∀ num : Nat, Val.Rep E Γ (natLitExpand1 natPos num) (Expr.natLit ηNat num)
  | 0 => by
    have hlv : (fun j : Fin 0 => (⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧ : Level ℓ)) = ![] :=
      funext fun j => j.elim0
    have h0 : (fun p : Fin 0 => (p.elim0 : Expr ζ ℓ n)) = ![] := funext fun p => p.elim0
    have h : Val.Rep E Γ (.neutral (.ctor natPos 0 0 #[] #[] #[] #[]) [])
        (.ctor ηNat ⟨0, by decide⟩ ⟨0, by decide⟩ (fun j => ⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧)
          (fun p => p.elim0) (fun f => f.elim0) (fun r => r.elim0)) :=
      Val.Rep.neutral (vsp := []) (sp' := [])
        (.ctor (s := 0) (c := 0) (fls := #[]) (vps := #[]) (vfds := #[]) (vrecFds := #[])
          (rls := Fin.elim0) (by decide) (by decide) hlu rfl (fun j => j.elim0)
          rfl (fun p => p.elim0) rfl (fun f => f.elim0) rfl (fun r => r.elim0))
        rfl (fun _ hi => absurd hi (by simp))
    simpa [natLitExpand1, Expr.natLit, Expr.zero, hlv, h0] using h
  | num + 1 => by
    have hlv : (fun j : Fin 0 => (⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧ : Level ℓ)) = ![] :=
      funext fun j => j.elim0
    have h0 : (fun p : Fin 0 => (p.elim0 : Expr ζ ℓ n)) = ![] := funext fun p => p.elim0
    have hrec : Val.Rep E Γ (.neutral (.natLit natPos num) []) (Expr.natLit ηNat num) :=
      .neutral (vsp := []) (sp' := []) (.natLit hlu) rfl (fun _ hi => absurd hi (by simp))
    have h : Val.Rep E Γ (.neutral (.ctor natPos 0 1 #[] #[] #[] #[.neutral (.natLit natPos num) []]) [])
        (.ctor ηNat ⟨0, by decide⟩ ⟨1, by decide⟩ (fun j => ⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧)
          (fun p => p.elim0) (fun f => f.elim0) (fun r => match r with | ⟨0, _⟩ => Expr.natLit ηNat num)) :=
      Val.Rep.neutral (vsp := []) (sp' := [])
        (.ctor (s := 0) (c := 1) (fls := #[]) (vps := #[]) (vfds := #[])
          (vrecFds := #[.neutral (.natLit natPos num) []]) (rls := Fin.elim0)
          (by decide) (by decide) hlu rfl (fun j => j.elim0)
          rfl (fun p => p.elim0) rfl (fun f => f.elim0) rfl
          (fun r => match r with | ⟨0, _⟩ => hrec))
        rfl (fun _ hi => absurd hi (by simp))
    have hexprEq :
        (Expr.ctor ηNat ⟨0, by decide⟩ ⟨1, by decide⟩ (fun j => ⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧)
          (fun p => p.elim0) (fun f => f.elim0) (fun r => match r with | ⟨0, _⟩ => Expr.natLit ηNat num) : Expr ζ ℓ n) =
        (Expr.natLit ηNat (num + 1) : Expr ζ ℓ n) := by
      change Expr.ctor ηNat ⟨0, by decide⟩ ⟨1, by decide⟩ _ _ _ _ =
        Expr.ctor ηNat ⟨0, by decide⟩ ⟨1, by decide⟩ ![] ![] ![] ![Expr.natLit ηNat num]
      congr 1
      funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl
    rwa [hexprEq] at h

private theorem strLit_typed_of_valid {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {sa : KStrAccel} (hsa : sa.Valid E) (str : String) :
    ∃ (ηNat : Head ζ (.inductive Nat.sig)) (ηList : Head ζ (.inductive List.sig))
      (ηChar : Head ζ (.inductive Char.sig))
      (ηOfNat : Head ζ (.const .def 0)) (ηOfList : Head ζ (.const .def 0))
      (strTy : Expr ζ 0 0) (strLv : Level 0),
      ζ.lookup sa.pos.natPos = some ⟨.inductive Nat.sig, ηNat⟩ ∧
      ζ.lookup sa.pos.listPos = some ⟨.inductive List.sig, ηList⟩ ∧
      ζ.lookup sa.pos.charPos = some ⟨.inductive Char.sig, ηChar⟩ ∧
      ζ.lookup sa.pos.charOfNatPos = some ⟨.const .def 0, ηOfNat⟩ ∧
      ζ.lookup sa.pos.stringOfListPos = some ⟨.const .def 0, ηOfList⟩ ∧
      KExpr.Denotes E 0 0 sa.stringType strTy ∧
      E[Γ] ⊢ (strTy.instL fun j => (⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧ : Level ℓ)).subst
        (Fin.elim0 : Subst ζ ℓ 0 n) : .sort (strLv{(Fin.elim0 : Param 0 → Level ℓ)}) ∧
      E[Γ] ⊢ Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str :
        (strTy.instL fun j => (⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧ : Level ℓ)).subst
          (Fin.elim0 : Subst ζ ℓ 0 n) := by
  cases hsa with
  | mk ηNat hN ηList hL hListBlk ηChar hC hCharLv ηOfNat hON hOfNatTy
      ηOfList hOL strTy hStrTyDen strLv hStrTySort hOfListTy =>
    have hfn : (fun j : Fin 0 => (⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧ : Level ℓ)) =
        (Fin.elim0 : Param 0 → Level ℓ) := funext fun j => j.elim0
    have hσ0 : E[Γ] ⊢ (Fin.elim0 : Subst ζ ℓ 0 n) ⊣ .nil := fun v => v.elim0
    have hstrTy' : E[Γ] ⊢ (strTy.instL (Fin.elim0 : Param 0 → Level ℓ)).subst (Fin.elim0 : Subst ζ ℓ 0 n) :
        .sort (strLv{(Fin.elim0 : Param 0 → Level ℓ)}) :=
      (hStrTySort.instLevel (Fin.elim0 : Param 0 → Level ℓ)).substitution hσ0
    have hOfNatTy' : E[Γ] ⊢ (.const ηOfNat ![] : Expr ζ ℓ n) : .forallE (.nat ηNat) (.char ηChar) := by
      simpa [Expr.nat, Expr.char, Fin.fun_vecEmpty] using
        (hOfNatTy.instLevel (Fin.elim0 : Param 0 → Level ℓ)).substitution hσ0
    have hOfListTy' : E[Γ] ⊢ (.const ηOfList ![] : Expr ζ ℓ n) :
        .forallE (.list ηList .zero (.char ηChar))
          (((strTy.instL (Fin.elim0 : Param 0 → Level ℓ)).subst (Fin.elim0 : Subst ζ ℓ 0 n)).wk) := by
      have h := (hOfListTy.instLevel (Fin.elim0 : Param 0 → Level ℓ)).substitution hσ0
      have hbody : Expr.subst (Subst.lift (Fin.elim0 : Subst ζ ℓ 0 n))
          (Expr.instL (Fin.elim0 : Param 0 → Level ℓ) strTy.wk) =
          (Expr.subst (Fin.elim0 : Subst ζ ℓ 0 n) (Expr.instL (Fin.elim0 : Param 0 → Level ℓ) strTy)).wk := by
        have hinst : Expr.instL (Fin.elim0 : Param 0 → Level ℓ) (strTy.rename (Ren.wkFrom 0)) =
            (Expr.instL (Fin.elim0 : Param 0 → Level ℓ) strTy).rename (Ren.wkFrom 0) :=
          Expr.instL_rename (Fin.elim0 : Param 0 → Level ℓ) (Ren.wkFrom 0) strTy
        rw [Expr.wk, Expr.wkFrom, hinst, Expr.rename_subst, Expr.wk, Expr.wkFrom, Expr.subst_rename]
        congr 1; funext v; exact v.elim0
      have h0 : Level.inst (Fin.elim0 : Param 0 → Level ℓ) Level.zero = Level.zero := Level.inst_zero _
      simpa [Expr.list, Expr.char, Fin.fun_vecEmpty, Fin.const_fin_one, InstLevel.inst, h0, hbody] using h
    have hcod : E[Γ.snoc (.list ηList .zero (.char ηChar))] ⊢
        ((strTy.instL (Fin.elim0 : Param 0 → Level ℓ)).subst (Fin.elim0 : Subst ζ ℓ 0 n)).wk :
        .sort (strLv{(Fin.elim0 : Param 0 → Level ℓ)}) :=
      hstrTy'.wk _
    have htyStr := Expr.strLit_typed hListBlk hCharLv hOfNatTy' hOfListTy' hcod str
    rw [Expr.inst_wk] at htyStr
    exact ⟨ηNat, ηList, ηChar, ηOfNat, ηOfList, strTy, strLv,
      hN, hL, hC, hON, hOL, hStrTyDen, hfn.symm ▸ hstrTy', hfn.symm ▸ htyStr⟩

private theorem valToNat_sound {ζ : Sigs} {E : Env ζ} {ℓ n natPos : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ηNat : Head ζ (.inductive Nat.sig)}
    (hlu : ζ.lookup natPos = some ⟨.inductive Nat.sig, ηNat⟩) :
    ∀ {v : Val} {e : Expr ζ ℓ n} {num : Nat},
      Val.Rep E Γ v e → valToNat? natPos v = some num →
      e = Expr.natLit ηNat num
  | .neutral (.natLit np num') [], e, num, hv, h => by
    unfold valToNat? at h
    by_cases heq : (np == natPos) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      simp only [beq_iff_eq] at heq; subst heq; subst h
      cases hv with | @neutral _ _ _ sp' hhd hlen _ =>
      cases sp' with | cons _ _ => simp at hlen | nil =>
      cases hhd with | natLit hlu' =>
      cases Option.some.inj (hlu.symm.trans hlu')
      rfl
    · simp [heq] at h
  | .neutral (.ctor pos 0 0 fls ps fds recFds) [], e, num, hv, h => by
    unfold valToNat? at h
    by_cases hc : (pos == natPos && fls.isEmpty && ps.isEmpty && fds.isEmpty && recFds.isEmpty) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨rfl, _⟩, _⟩, _⟩, _⟩ := hc; subst h
      cases hv with | @neutral _ _ _ sp' hhd hlen _ =>
      cases sp' with | cons _ _ => simp at hlen | nil =>
      cases hhd with | ctor _ _ hlu' _ _ _ _ _ _ _ _ =>
      cases Option.some.inj (hlu.symm.trans hlu')
      simp only [applySpine, Expr.natLit, Expr.zero]
      congr 1 <;> funext x <;> exact x.elim0
    · simp [hc] at h
  | .neutral (.ctor pos 0 1 fls ps fds recFds) [], e, num, hv, h => by
    unfold valToNat? at h
    by_cases hc : (pos == natPos && fls.isEmpty && ps.isEmpty && fds.isEmpty) = true
    · simp only [hc, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨rfl, _⟩, _⟩, _⟩ := hc
      by_cases hsz1 : recFds.size = 1
      · simp only [hsz1, ↓reduceDIte, Option.map_eq_some_iff] at h
        obtain ⟨m, hm, rfl⟩ := h
        cases hv with | @neutral _ _ _ sp' hhd hlen _ =>
        cases sp' with | cons _ _ => simp at hlen | nil =>
        cases hhd with | @ctor _ _ _ _ _ _ _ _ _ _ _ hs' hc' fds' recFds' hlu' _ _ _ _ _ _ hrecSz hdrec =>
        cases Option.some.inj (hlu.symm.trans hlu')
        have hrec0 : Val.Rep E Γ (recFds[0]'(by omega)) (recFds' ⟨0, Nat.zero_lt_one⟩) := hdrec ⟨0, Nat.zero_lt_one⟩
        have _ : sizeOf (recFds[0]'(by omega)) < sizeOf (Val.neutral (.ctor pos 0 1 fls ps fds recFds) []) := by
          have := Array.sizeOf_lt_of_mem (Array.getElem_mem (show 0 < recFds.size by omega))
          simp_wf; omega
        have ihm := valToNat_sound hlu hrec0 hm
        have hrecEq : recFds' = ![Expr.natLit ηNat m] := by
          funext ⟨i, hi⟩
          have hi0 : i = 0 := by change i < 1 at hi; omega
          subst hi0; exact ihm
        simp only [applySpine, Expr.natLit, Expr.succ, hrecEq]
        congr 1 <;> funext x <;> exact x.elim0
      · simp [hsz1] at h
    · simp [hc] at h
  | .sort _, _, _, _, h | .lam _ _ _, _, _, _, h | .pi _ _ _, _, _, _, h | .lamType _ _ _, _, _, _, h => by
    simp [valToNat?] at h
  | .neutral (.var _ _) _, _, _, _, h | .neutral (.const _ _) _, _, _, _, h
  | .neutral (.ind _ _ _ _ _) _, _, _, _, h | .neutral (.recr _ _ _ _ _ _ _ _ _) _, _, _, _, h
  | .neutral (.structProj _ _ _ _ _ _) _, _, _, _, h | .neutral (.quot _ _ _ _) _, _, _, _, h
  | .neutral (.quotMk _ _ _ _ _) _, _, _, _, h | .neutral (.quotLift _ _ _ _ _ _ _ _ _) _, _, _, _, h
  | .neutral (.quotInd _ _ _ _ _ _ _) _, _, _, _, h | .neutral (.strLit _ _) _, _, _, _, h
  | .neutral (.proj _ _ _ _ _) _, _, _, _, h => by
    simp [valToNat?] at h
  | .neutral (.natLit _ _) (_ :: _), _, _, _, h => by simp [valToNat?] at h
  | .neutral (.ctor _ _ _ _ _ _ _) (_ :: _), _, _, _, h => by simp [valToNat?] at h
  | .neutral (.ctor _ (_ + 1) _ _ _ _ _) [], _, _, _, h => by simp [valToNat?] at h
  | .neutral (.ctor _ 0 (_ + 2) _ _ _ _) [], _, _, _, h => by simp [valToNat?] at h
termination_by v _ _ _ _ => sizeOf v

private theorem splitFirstTwoArgs_eq {sp : List Val} {va vb : Val} {rest : List Val}
    (h : splitFirstTwoArgs sp = some (va, vb, rest)) :
    sp = rest ++ [vb, va] := by
  unfold splitFirstTwoArgs at h
  cases hrev : sp.reverse with
  | nil => rw [hrev] at h; cases h
  | cons a t =>
    cases t with
    | nil => rw [hrev] at h; cases h
    | cons b r =>
      rw [hrev] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have := congrArg List.reverse hrev
      simpa [List.reverse_reverse] using this

private theorem applySpine_append {ζ : Sigs} {ℓ n : Nat} (f : Expr ζ ℓ n) :
    ∀ (xs ys : List (Expr ζ ℓ n)), applySpine f (xs ++ ys) = applySpine (applySpine f ys) xs
  | [], _ => rfl
  | x :: xs, ys => by
    simp only [List.cons_append, applySpine]
    exact congrArg (fun g => Expr.app g x) (applySpine_append f xs ys)

private theorem evalAccelBinOpVal_rep {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {ka : KAccel} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hka : ka.Valid E) {pos natP a b : Nat}
    {ηNat : Head ζ (.inductive Nat.sig)} {kind : ConstKind} {ηOp : Head ζ (.const kind 0)}
    (hnatP : ka.natPos? = some natP)
    (hluNat : ζ.lookup natP = some ⟨.inductive Nat.sig, ηNat⟩)
    (hluOp : ζ.lookup pos = some ⟨.const kind 0, ηOp⟩)
    {out : Sum (Nat × Nat) (Nat × Bool)}
    (h : ka.evalBinOp pos a b = some out) :
    ∃ res' : Expr ζ ℓ n,
      Val.Rep E Γ (evalAccelBinOpVal out) res' ∧
      ∀ T, E[Γ] ⊢ Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat b) : T →
        E[Γ] ⊢ Expr.op₂ ηOp (Expr.natLit ηNat a) (Expr.natLit ηNat b) ≡ res' : T := by
  have hsound := ka.evalBinOp_sound (Γ := Γ) hka hluNat hluOp h
  cases out with
  | inl p =>
    rcases p with ⟨natP', r⟩
    obtain ⟨ηNat', hluNat', heq⟩ := hsound
    have hnatEq : natP' = natP := by
      clear hE hΓ hka hluNat hluOp
      have hstep : ∀ (b : Bool) (t e : Option (Nat × Nat ⊕ Nat × Bool)),
          (if b = true then t else e) = some (.inl (natP', r)) →
          t = some (.inl (natP', r)) ∨ e = some (.inl (natP', r)) := by
        intro b t e h'; cases b <;> simp at h' ⊢ <;> [exact Or.inr h'; exact Or.inl h']
      unfold KAccel.evalBinOp at h
      rw [hnatP] at h
      repeat (rcases hstep _ _ _ h with h | h; · (cases hb : ka.boolPos? <;> simp [Option.map, hb] at h <;> exact h.1.symm))
      cases h
    refine ⟨Expr.natLit ηNat' r,
      .neutral (vsp := []) (sp' := []) (.natLit hluNat') rfl (fun _ hi => absurd hi (by simp)),
      fun T hT => Defeq.retype hE hΓ (heq hnatEq) hT⟩
  | inr p =>
    rcases p with ⟨boolP', r⟩
    obtain ⟨ηBool, hluBool, heq⟩ := hsound
    refine ⟨Expr.boolLit ηBool r, ?_, fun T hT => Defeq.retype hE hΓ (heq hnatP) hT⟩
    have hlv : (fun j : Fin 0 => (⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧ : Level ℓ)) = ![] :=
      funext fun j => j.elim0
    have h0 : (fun p : Fin 0 => (p.elim0 : Expr ζ ℓ n)) = ![] := funext fun p => p.elim0
    cases r with
    | false =>
      have hv : Val.Rep E Γ (.neutral (.ctor boolP' 0 0 #[] #[] #[] #[]) [])
          (.ctor ηBool ⟨0, by decide⟩ ⟨0, by decide⟩ (fun j => ⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧)
            (fun p => p.elim0) (fun f => f.elim0) (fun r => r.elim0)) :=
        Val.Rep.neutral (vsp := []) (sp' := [])
          (.ctor (s := 0) (c := 0) (fls := #[]) (vps := #[]) (vfds := #[]) (vrecFds := #[])
            (rls := Fin.elim0) (by decide) (by decide) hluBool rfl (fun j => j.elim0)
            rfl (fun p => p.elim0) rfl (fun f => f.elim0) rfl (fun r => r.elim0))
          rfl (fun _ hi => absurd hi (by simp))
      simpa [evalAccelBinOpVal, Expr.boolLit, Expr.boolFalse, hlv, h0] using hv
    | true =>
      have hv : Val.Rep E Γ (.neutral (.ctor boolP' 0 1 #[] #[] #[] #[]) [])
          (.ctor ηBool ⟨0, by decide⟩ ⟨1, by decide⟩ (fun j => ⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧)
            (fun p => p.elim0) (fun f => f.elim0) (fun r => r.elim0)) :=
        Val.Rep.neutral (vsp := []) (sp' := [])
          (.ctor (s := 0) (c := 1) (fls := #[]) (vps := #[]) (vfds := #[]) (vrecFds := #[])
            (rls := Fin.elim0) (by decide) (by decide) hluBool rfl (fun j => j.elim0)
            rfl (fun p => p.elim0) rfl (fun f => f.elim0) rfl (fun r => r.elim0))
          rfl (fun _ hi => absurd hi (by simp))
      simpa [evalAccelBinOpVal, Expr.boolLit, Expr.boolTrue, hlv, h0] using hv

private theorem strLit_instL_subst_eq {ζ : Sigs} {ℓ₁ ℓ₂ k n : Nat}
    (ls : Fin ℓ₁ → Level ℓ₂) (σ : Subst ζ ℓ₂ k n)
    (ηNat : Head ζ (.inductive Nat.sig)) (ηList : Head ζ (.inductive List.sig))
    (ηChar : Head ζ (.inductive Char.sig)) (ηOfNat ηOfList : Head ζ (.const .def 0))
    (str : String) :
    Expr.subst σ (Expr.instL ls (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str : Expr ζ ℓ₁ k)) =
      Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str := by
  unfold Expr.strLit Expr.stringOfList
  rw [show Expr.instL ls ((Expr.const ηOfList ![]).app (Expr.charList ηNat ηList ηChar ηOfNat str.toList) : Expr ζ ℓ₁ k) =
      (Expr.const ηOfList ![]).app (Expr.charList ηNat ηList ηChar ηOfNat str.toList) from by
    change ((Expr.const ηOfList ![]).app (Expr.charList ηNat ηList ηChar ηOfNat str.toList) : Expr ζ ℓ₁ k){ls} = _
    rw [Expr.instL_app, Expr.charList_instL]
    simp [InstLevel.inst, Expr.instL, Fin.fun_vecEmpty]]
  rw [Expr.subst, Expr.charList_subst]
  simp [Expr.subst]

/-! ### Step 1: `eval_step` -/

private theorem eval_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) :
    ∀ {e : KExpr} {ρ : VEnv} {v : Val} {st st' : Store},
      StoreInv E ℓ st →
      evalM kE ka ℓ (fuel + 1) e ρ st = some (v, st') →
      EvalPost E ℓ e ρ v ∧ StoreInv E ℓ st' := by
  intro e ρ v st st' hst hev
  unfold evalM at hev
  refine withCache_sound hst (fun s v₀ hs h => hs.1 e ρ v₀ h) (fun s v₀ hs hp => hs.insertEval hp) ?_ ?_ hev
  · refine (?_ : StorePres (StoreInv E ℓ) _).pres; cases e <;> store_pres ih
  · intro v₀ s' hev n ℓ₀ k Γ ls σ e' hΓ hden hρ
    change ∃ r : Expr ζ ℓ n, Val.Rep E Γ v₀ r ∧
      ∀ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T →
        E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ ≡ r : T
    cases hρ with | @mk flsρ vsρ _ _ _ _ hρls hdρls hρvs hdρvs =>
    have hρ' := EnvRep.mk hρls hdρls hρvs hdρvs
    cases hden with
    | @bvar _ idx hlt =>
      simp only [StoreM.ofOption, VEnv.values] at hev
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq, Prod.mk.injEq] at hev
      obtain ⟨rfl, _⟩ := hev
      refine ⟨σ ⟨k - 1 - idx, by omega⟩, hdρvs idx hlt, fun T ht => ?_⟩
      simpa [Expr.instL, Expr.subst] using ht
    | @sort _ fl rl hl =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      refine ⟨.sort ⟦rl.inst ls⟧, .sort (hl.inst hρls hdρls), fun T ht => ?_⟩
      simpa [Expr.instL, Expr.subst, level_inst_mk] using ht
    | @const _ pos nlevels kind η fls rls hlu hsz hdls =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      refine ⟨.const η (fun j => ⟦(rls j).inst ls⟧),
        .neutral (sp' := []) (.const hlu (by simp [hsz]) (envRep_inst_levels hsz hdls hρls hdρls)) rfl
          (fun _ hi => absurd hi (by simp)),
        fun T ht => ?_⟩
      simpa [Expr.instL, Expr.subst, level_mk_inst_fn] using ht
    | @ind _ pos s ι η fls fps fis rls ps' hs is' hlu hls hdls hps hdps his hdis =>
      obtain ⟨vps, s₁, hmp, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨vis, s₂, hmi, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      obtain ⟨hvps, hs₁, rps, hrps, hdefps⟩ := eval_array_sound ih hst hΓ hps hdps hρ' hmp
      obtain ⟨hvis, _, ris, hris, hdefis⟩ := eval_array_sound ih hs₁ hΓ his hdis hρ' hmi
      refine ⟨.ind η ⟨s, hs⟩ (fun j => ⟦(rls j).inst ls⟧) rps ris,
        .neutral (sp' := []) (.ind hs hlu (by simp [hls]) (envRep_inst_levels hls hdls hρls hdρls) hvps hrps hvis hris)
          rfl (fun _ hi => absurd hi (by simp)),
        fun T ht => ?_⟩
      simp only [Expr.instL, Expr.subst, level_mk_inst_fn] at ht ⊢
      have ⟨ps₁, is₁, hps₁, his₁, hT⟩ := Defeq.ind_inv ht
      have hps₂ := fun p => (hps₁ p).trans (hdefps p _ (hps₁ p).right)
      have his₂ := fun i => (his₁ i).trans (hdefis i _ (his₁ i).right)
      exact hT.symm.conv ((Defeq.indDF hps₁ his₁).symm.trans (Defeq.indDF hps₂ his₂))
    | @ctor _ pos s c ι η fls fps ffds frecFds rls ps' hs hc fds' recFds'
        hlu hls hdls hps hdps hfds hdfds hrec hdrec =>
      obtain ⟨vps, s₁, hmp, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨vfds, s₂, hmf, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨vrec, s₃, hmr, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      obtain ⟨hvps, hs₁, rps, hrps, hdefps⟩ := eval_array_sound ih hst hΓ hps hdps hρ' hmp
      obtain ⟨hvfds, hs₂, rfds, hrfds, hdeffds⟩ := eval_array_sound ih hs₁ hΓ hfds hdfds hρ' hmf
      obtain ⟨hvrec, _, rrec, hrrec, hdefrec⟩ := eval_array_sound ih hs₂ hΓ hrec hdrec hρ' hmr
      refine ⟨.ctor η ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦(rls j).inst ls⟧) rps rfds rrec,
        .neutral (sp' := []) (.ctor hs hc hlu (by simp [hls]) (envRep_inst_levels hls hdls hρls hdρls)
          hvps hrps hvfds hrfds hvrec hrrec) rfl (fun _ hi => absurd hi (by simp)),
        fun T ht => ?_⟩
      simp only [Expr.instL, Expr.subst, level_mk_inst_fn] at ht ⊢
      have hB := hE.inductiveWF η
      have ⟨ps₁, fds₁, rec₁, hps₁, hfds₁, hrec₁, _, hT⟩ := Defeq.ctor_inv ht
      have hps₂ := fun p => (hps₁ p).trans (hdefps p _ (hps₁ p).right)
      have hfds₂ := fun f => (hfds₁ f).trans (hdeffds f _ (hfds₁ f).right)
      have hrec₂ := fun f => (hrec₁ f).trans (hdefrec f _ (hrec₁ f).right)
      have hleft := Defeq.ctorDF hps₁ hfds₁ hrec₁
        (fun f => hB.ordinaryFieldExpr_congr _ _ f hps₁ (fun g _ => hfds₁ g))
        (fun f => (hB.recursiveFieldExpr_congr _ _ f hps₁ hfds₁).choose_spec)
        (Defeq.indDF hps₁ fun i => hB.targetIndex_congr _ _ i hps₁ hfds₁)
      have hright := Defeq.ctorDF hps₂ hfds₂ hrec₂
        (fun f => hB.ordinaryFieldExpr_congr _ _ f hps₂ (fun g _ => hfds₂ g))
        (fun f => (hB.recursiveFieldExpr_congr _ _ f hps₂ hfds₂).choose_spec)
        (Defeq.indDF hps₂ fun i => hB.targetIndex_congr _ _ i hps₂ hfds₂)
      exact hT.symm.conv (hleft.symm.trans hright)
    | @recr _ pos sNat ι η s fls fl fps fms fmins fis fmaj rls rl ps' ms' mins' is' maj'
        hlu hs hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj =>
      obtain ⟨vps, s₁, hmp, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨vms, s₂, hmm, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨vmins, s₃, hmmin, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨vis, s₄, hmi, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨vmaj, s₅, hmaj, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      obtain ⟨hvps, hs₁, rps, hrps, hdefps⟩ := eval_array_sound ih hst hΓ hps hdps hρ' hmp
      obtain ⟨hs₂, hvms_sz, hvms_get⟩ := mapMStore_eq_some hs₁ (fun _ _ _ _ h1 h => ih.eval_inv h1 h) hmm
      have hvms : vms.size = ι.motiveCount := hvms_sz.trans hms
      have hallms : ∀ t : ι.SortIdx,
          ∃ r, Val.Rep E Γ (vms[ι.motiveIdx t]'(hvms.symm ▸ ι.motiveIdx_lt t)) r ∧
          ∀ T, E[Γ] ⊢ ((ms' t).instL fun j => ⟦ls j⟧).subst σ : T →
            E[Γ] ⊢ ((ms' t).instL fun j => ⟦ls j⟧).subst σ ≡ r : T := fun t => by
        obtain ⟨sa, _, hsa, _, hmt⟩ := hvms_get _ (hms.symm ▸ ι.motiveIdx_lt t) (hvms.symm ▸ ι.motiveIdx_lt t)
        exact ih.eval hsa hΓ (hdms t) hρ' hmt
      choose rms hrms hdefms using hallms
      obtain ⟨hs₃, hvmins_sz, hvmins_get⟩ := mapMStore_eq_some hs₂ (fun _ _ _ _ h1 h => ih.eval_inv h1 h) hmmin
      have hvmins : vmins.size = ι.minorCount := hvmins_sz.trans hmins
      have hallmins : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
          ∃ r, Val.Rep E Γ (vmins[ι.minorIdx t c]'(hvmins.symm ▸ ι.minorIdx_lt t c)) r ∧
          ∀ T, E[Γ] ⊢ ((mins' t c).instL fun j => ⟦ls j⟧).subst σ : T →
            E[Γ] ⊢ ((mins' t c).instL fun j => ⟦ls j⟧).subst σ ≡ r : T := fun t c => by
        obtain ⟨sa, _, hsa, _, hmt⟩ := hvmins_get _ (hmins.symm ▸ ι.minorIdx_lt t c) (hvmins.symm ▸ ι.minorIdx_lt t c)
        exact ih.eval hsa hΓ (hdmins t c) hρ' hmt
      choose rmins hrmins hdefmins using hallmins
      obtain ⟨hvis, hs₄, ris, hris, hdefis⟩ := eval_array_sound ih hs₃ hΓ his hdis hρ' hmi
      obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.eval hs₄ hΓ hdmaj hρ' hmaj
      refine ⟨.recr η s (fun j => ⟦(rls j).inst ls⟧) ⟦rl.inst ls⟧ rps rms rmins ris rmaj,
        .neutral (sp' := []) (.recr hlu hs (by simp [hls]) (envRep_inst_levels hls hdls hρls hdρls)
          (hdl.inst hρls hdρls) hvps hrps hvms hrms hvmins hrmins hvis hris hrmaj)
          rfl (fun _ hi => absurd hi (by simp)),
        fun T ht => ?_⟩
      simp only [Expr.instL, Expr.subst, level_inst_mk] at ht ⊢
      have hB := hE.inductiveWF η
      have ⟨ps₁, ms₁, mins₁, is₁, maj₁, hallowed, hps₁, hms₁, hmins₁, his₁, hmaj₁, hres, hT⟩ :=
        Defeq.recr_inv ht
      have hps₂ := fun p => (hps₁ p).trans (hdefps p _ (hps₁ p).right)
      have hms₂ := fun t => (hms₁ t).trans (hdefms t _ (hms₁ t).right)
      have hmins₂ := fun t c => (hmins₁ t c).trans (hdefmins t c _ (hmins₁ t c).right)
      have his₂ := fun i => (his₁ i).trans (hdefis i _ (his₁ i).right)
      have hmaj₂ := hmaj₁.trans (hdefmaj _ hmaj₁.right)
      have hres₂ := hB.motiveResult_congr s hΓ hps₂ (hms₂ s) his₂ hmaj₂
      exact hT.symm.conv
        ((Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₁ hmaj₁ hres).symm.trans
          (Defeq.recrDF hallowed hps₂ hms₂ hmins₂ his₂ hmaj₂ hres₂))
    | @quot _ pos η fl rl kα kr α' r' hlu hl hdα hdr =>
      obtain ⟨vα, s₁, hα, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨vr, s₂, hr, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      have hs₁ := ih.eval_inv hst hα
      obtain ⟨rα, hrα, hdefα⟩ := ih.eval hst hΓ hdα hρ' hα
      obtain ⟨rr, hrr, hdefr⟩ := ih.eval hs₁ hΓ hdr hρ' hr
      refine ⟨.quot η ⟦rl.inst ls⟧ rα rr,
        .neutral (sp' := []) (.quot hlu (hl.inst hρls hdρls) hrα hrr) rfl (fun _ hi => absurd hi (by simp)),
        fun T ht => ?_⟩
      simp only [Expr.instL, Expr.subst, level_inst_mk] at ht ⊢
      have ⟨hαt, hrt⟩ := Defeq.quot_formation_inv ht
      exact ht.quot_inv.symm.conv (.quotDF (hdefα _ hαt) (hdefr _ hrt))
    | @quotMk _ pos η fl rl kα kr ka α' r' a' hlu hl hdα hdr hda =>
      obtain ⟨vα, s₁, hα, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨vr, s₂, hr, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨va, s₃, ha, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      have hs₁ := ih.eval_inv hst hα
      have hs₂ := ih.eval_inv hs₁ hr
      obtain ⟨rα, hrα, hdefα⟩ := ih.eval hst hΓ hdα hρ' hα
      obtain ⟨rr, hrr, hdefr⟩ := ih.eval hs₁ hΓ hdr hρ' hr
      obtain ⟨ra, hra, hdefa⟩ := ih.eval hs₂ hΓ hda hρ' ha
      refine ⟨.quotMk η ⟦rl.inst ls⟧ rα rr ra,
        .neutral (sp' := []) (.quotMk hlu (hl.inst hρls hdρls) hrα hrr hra) rfl (fun _ hi => absurd hi (by simp)),
        fun T ht => ?_⟩
      simp only [Expr.instL, Expr.subst, level_inst_mk] at ht ⊢
      have ⟨α₁, r₁, a₁, hα₁, hr₁, ha₁, hT⟩ := Defeq.quotMk_prem ht
      have hα₂ := hα₁.trans (hdefα _ hα₁.right)
      have hr₂ := hr₁.trans (hdefr _ hr₁.right)
      have ha₂ := ha₁.trans (hdefa _ ha₁.right)
      exact hT.symm.conv ((Defeq.quotMkDF hα₁ hr₁ ha₁).symm.trans (Defeq.quotMkDF hα₂ hr₂ ha₂))
    | @quotLift _ pos η fl₁ fl₂ rl₁ rl₂ kα kr kβ kf kh ka α' r' β' f' h' a' hlu hl₁ hl₂ hdα hdr hdβ hdf hdh hda =>
      obtain ⟨vα, s₁, hα, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨vr, s₂, hr, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨vβ, s₃, hβ, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨vf, s₄, hf, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨vh, s₅, hh, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨va, s₆, ha, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      have hs₁ := ih.eval_inv hst hα
      have hs₂ := ih.eval_inv hs₁ hr
      have hs₃ := ih.eval_inv hs₂ hβ
      have hs₄ := ih.eval_inv hs₃ hf
      have hs₅ := ih.eval_inv hs₄ hh
      obtain ⟨rα, hrα, hdefα⟩ := ih.eval hst hΓ hdα hρ' hα
      obtain ⟨rr, hrr, hdefr⟩ := ih.eval hs₁ hΓ hdr hρ' hr
      obtain ⟨rβ, hrβ, hdefβ⟩ := ih.eval hs₂ hΓ hdβ hρ' hβ
      obtain ⟨rf, hrf, hdeff⟩ := ih.eval hs₃ hΓ hdf hρ' hf
      obtain ⟨rh, hrh, hdefh⟩ := ih.eval hs₄ hΓ hdh hρ' hh
      obtain ⟨ra, hra, hdefa⟩ := ih.eval hs₅ hΓ hda hρ' ha
      refine ⟨.quotLift η ⟦rl₁.inst ls⟧ ⟦rl₂.inst ls⟧ rα rr rβ rf rh ra,
        .neutral (sp' := []) (.quotLift hlu (hl₁.inst hρls hdρls) (hl₂.inst hρls hdρls)
          hrα hrr hrβ hrf hrh hra) rfl (fun _ hi => absurd hi (by simp)),
        fun T ht => ?_⟩
      simp only [Expr.instL, Expr.subst, level_inst_mk] at ht ⊢
      have ⟨α₁, r₁, β₁, f₁, h₁, a₁, hα₁, hr₁, hβ₁, hf₁, hh₁, ha₁, hT⟩ := Defeq.quotLift_prem ht
      exact hT.symm.conv
        ((Defeq.quotLiftDF hα₁ hr₁ hβ₁ hf₁ hh₁ ha₁).symm.trans
          (Defeq.quotLiftDF (hα₁.trans (hdefα _ hα₁.right)) (hr₁.trans (hdefr _ hr₁.right))
            (hβ₁.trans (hdefβ _ hβ₁.right)) (hf₁.trans (hdeff _ hf₁.right))
            (hh₁.trans (hdefh _ hh₁.right)) (ha₁.trans (hdefa _ ha₁.right))))
    | @quotInd _ pos η fl rl kα kr kβ kf ka α' r' β' f' a' hlu hl hdα hdr hdβ hdf hda =>
      obtain ⟨vα, s₁, hα, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨vr, s₂, hr, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨vβ, s₃, hβ, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨vf, s₄, hf, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨va, s₅, ha, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      have hs₁ := ih.eval_inv hst hα
      have hs₂ := ih.eval_inv hs₁ hr
      have hs₃ := ih.eval_inv hs₂ hβ
      have hs₄ := ih.eval_inv hs₃ hf
      obtain ⟨rα, hrα, hdefα⟩ := ih.eval hst hΓ hdα hρ' hα
      obtain ⟨rr, hrr, hdefr⟩ := ih.eval hs₁ hΓ hdr hρ' hr
      obtain ⟨rβ, hrβ, hdefβ⟩ := ih.eval hs₂ hΓ hdβ hρ' hβ
      obtain ⟨rf, hrf, hdeff⟩ := ih.eval hs₃ hΓ hdf hρ' hf
      obtain ⟨ra, hra, hdefa⟩ := ih.eval hs₄ hΓ hda hρ' ha
      refine ⟨.quotInd η ⟦rl.inst ls⟧ rα rr rβ rf ra,
        .neutral (sp' := []) (.quotInd hlu (hl.inst hρls hdρls) hrα hrr hrβ hrf hra) rfl
          (fun _ hi => absurd hi (by simp)),
        fun T ht => ?_⟩
      simp only [Expr.instL, Expr.subst, level_inst_mk] at ht ⊢
      have ⟨α₁, r₁, β₁, f₁, a₁, hα₁, hr₁, hβ₁, hf₁, ha₁, hres, hT⟩ := Defeq.quotInd_prem ht
      have hβ₂ := hβ₁.trans (hdefβ _ hβ₁.right)
      have ha₂ := ha₁.trans (hdefa _ ha₁.right)
      have ⟨_, hm⟩ := hβ₁.regular
      have ⟨⟨_, hq⟩, ⟨_, hp⟩⟩ := hm.forallE_inv
      have hres₂ : E[Γ] ⊢ .app β₁ a₁ ≡ .app rβ ra : .prop :=
        .appDF hq hp hβ₂ ha₂ (hp.inst_congr ha₂)
      exact hT.symm.conv
        ((Defeq.quotIndDF hα₁ hr₁ hβ₁ hf₁ ha₁ hres).symm.trans
          (Defeq.quotIndDF (hα₁.trans (hdefα _ hα₁.right)) (hr₁.trans (hdefr _ hr₁.right))
            hβ₂ (hf₁.trans (hdeff _ hf₁.right)) ha₂ hres₂))
    | @natLit _ np num ηNat hlu =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      refine ⟨Expr.natLit ηNat num,
        .neutral (sp' := []) (.natLit hlu) rfl (fun _ hi => absurd hi (by simp)),
        fun T ht => ?_⟩
      rw [show Expr.instL (fun j => (⟦ls j⟧ : Level ℓ)) (Expr.natLit ηNat num) = Expr.natLit ηNat num from
        Expr.natLit_instL _ ηNat num, Expr.natLit_subst] at ht ⊢
      exact ht
    | @strLit _ spStr str ηNat ηList ηChar ηOfNat ηOfList hN hL hC hON hOL =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      refine ⟨Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str,
        .neutral (sp' := []) (.strLit hN hL hC hON hOL) rfl (fun _ hi => absurd hi (by simp)),
        fun T ht => ?_⟩
      have hcl : Expr.subst σ (Expr.instL (fun j => (⟦ls j⟧ : Level ℓ))
          (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str : Expr ζ ℓ₀ k)) =
          Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str := by
        unfold Expr.strLit Expr.stringOfList
        rw [show Expr.instL (fun j => (⟦ls j⟧ : Level ℓ))
            ((Expr.const ηOfList ![]).app (Expr.charList ηNat ηList ηChar ηOfNat str.toList) : Expr ζ ℓ₀ k) =
            (Expr.const ηOfList ![]).app (Expr.charList ηNat ηList ηChar ηOfNat str.toList) from by
          change ((Expr.const ηOfList ![]).app (Expr.charList ηNat ηList ηChar ηOfNat str.toList) : Expr ζ ℓ₀ k){fun j => (⟦ls j⟧ : Level ℓ)} = _
          rw [Expr.instL_app, Expr.charList_instL]
          simp [InstLevel.inst, Expr.instL, Fin.fun_vecEmpty]]
        rw [Expr.subst, Expr.charList_subst]
        simp [Expr.subst]
      rw [hcl] at ht ⊢
      exact ht
    | @proj _ pu p s ι η ηU hs c hi lsP vP psP fieldIdxNat fieldIdx fe e' hluU hlu hfi hOK hde =>
      obtain ⟨ve, s₁, hevE, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      obtain ⟨re, hre, hdefe⟩ := ih.eval hst hΓ hde hρ' hevE
      let ls' : Fin ι.nlevels → Level ℓ := fun j => (lsP j){fun m => (⟦ls m⟧ : Level ℓ)}
      let v' : Level ℓ := vP{fun m => (⟦ls m⟧ : Level ℓ)}
      let ps' : Fin ι.nparams → Expr ζ ℓ n := fun q => ((psP q).instL fun m => ⟦ls m⟧).subst σ
      have hOK' : GenericProjOK E η ηU ⟨s, hs⟩ c hi ls' v' fieldIdx := hOK.instL (fun m => (⟦ls m⟧ : Level ℓ))
      refine ⟨canonicalProjTerm E η ηU ⟨s, hs⟩ c hi ls' v' ps' fieldIdx re,
        .neutral (sp' := []) (.proj hs hi hluU hlu hfi hOK' hre) rfl (fun _ hi => absurd hi (by simp)),
        fun T ht => ?_⟩
      rw [show Expr.instL (fun m => (⟦ls m⟧ : Level ℓ)) (canonicalProjTerm E η ηU ⟨s, hs⟩ c hi lsP vP psP fieldIdx e') =
          canonicalProjTerm E η ηU ⟨s, hs⟩ c hi ls' v' (fun q => (psP q).instL fun m => ⟦ls m⟧) fieldIdx
            (e'.instL fun m => ⟦ls m⟧) from canonicalProjTerm_instL ..,
        canonicalProjTerm_subst] at ht ⊢
      have hB := hE.inductiveWF η
      have ⟨ps₁, _, _, is₁, maj₁, _, hps₁, _, _, _, hmaj₁, _, _⟩ := Defeq.recr_inv ht
      have hpsu : ∀ q, E[Γ] ⊢ ps' q : (E.get η).block.paramType ls' ps' q := fun q => hB.paramType_conv q hps₁
      have his₁ : is₁ = hi.elim := funext hi.elim
      rw [Inductive.sortType_inl, his₁] at hmaj₁
      have hmajTy : E[Γ] ⊢ (e'.instL fun m => ⟦ls m⟧).subst σ : .ind η ⟨s, hs⟩ ls' ps' hi.elim :=
        (TypeEq.ofDefEq (Defeq.indDF hps₁ hi.elim)).conv hmaj₁.right
      have hmeq := hdefe _ hmajTy
      exact Defeq.retype hE hΓ (hOK'.congr hE hpsu hmeq) ht
    | @app _ kf ka f' a' hdf hda =>
      obtain ⟨vf, s₁, hf, hev⟩ := storeM_bind_eq_some hev
      obtain ⟨va, s₂, ha, hev⟩ := storeM_bind_eq_some hev
      have hs₁ := ih.eval_inv hst hf
      have hs₂ := ih.eval_inv hs₁ ha
      obtain ⟨rf, hrf, hdeff⟩ := ih.eval hst hΓ hdf hρ' hf
      obtain ⟨ra, hra, hdefa⟩ := ih.eval hs₁ hΓ hda hρ' ha
      obtain ⟨r, hr, hdefr⟩ := ih.apply hs₂ hΓ hrf hra hev
      refine ⟨r, hr, fun T ht => ?_⟩
      simp only [Expr.instL, Expr.subst] at ht ⊢
      have ⟨_, _, hft, hat, hT⟩ := Defeq.app_inv ht
      have ⟨_, hπ⟩ := hft.regular
      have ⟨⟨_, ht₁⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
      have hf' := hdeff _ hft
      have ha' := hdefa _ hat
      have happ : E[Γ] ⊢ .app _ _ ≡ .app rf ra : T :=
        hT.symm.conv (.appDF ht₁ ht' hf' ha' (ht'.inst_congr ha'))
      exact happ.trans (hdefr T happ.right)
    | lam hdd hdb =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      exact ⟨_, .lam hρ' hdd hdb, fun _ ht => ht⟩
    | forallE hdd hdb =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hev
      exact ⟨_, .pi hρ' hdd hdb, fun _ ht => ht⟩
    | @letE _ kt kv kb t' v' b' hdt hdv hdb =>
      obtain ⟨vv, s₁, hv, hev⟩ := storeM_bind_eq_some hev
      have hs₁ := ih.eval_inv hst hv
      obtain ⟨rv, hrv, hdefv⟩ := ih.eval hst hΓ hdv hρ' hv
      obtain ⟨r, hr, hdefr⟩ := ih.eval hs₁ hΓ hdb (hρ'.push hrv) hev
      refine ⟨r, hr, fun T ht => ?_⟩
      simp only [Expr.instL, Expr.subst] at ht ⊢
      have hzeta := WHRed.zeta_defeq hE hΓ ht
      have ⟨_, _, hvalt, _, _⟩ := Defeq.letE_inv ht hΓ
      have heqv := hdefv _ hvalt
      have hinst_ty : E[Γ] ⊢ (b'.instL fun j => ⟦ls j⟧).subst (σ.extend ((v'.instL fun j => ⟦ls j⟧).subst σ)) : T := by
        rw [← Expr.inst_subst_lift]; exact hzeta.right
      have hsub : E[Γ] ⊢ (b'.instL fun j => ⟦ls j⟧).subst (σ.extend ((v'.instL fun j => ⟦ls j⟧).subst σ)) ≡
          (b'.instL fun j => ⟦ls j⟧).subst (σ.extend rv) : T :=
        Defeq.subst_congr_or_eq hE hΓ (fun w => by
          cases w using Fin.lastCases with
          | last => exact .inr ⟨_, by simpa using heqv⟩
          | cast u => exact .inl (by simp)) hinst_ty
      have hsub' : E[Γ] ⊢ ((b'.instL fun j => ⟦ls j⟧).subst σ.lift).inst ((v'.instL fun j => ⟦ls j⟧).subst σ) ≡
          (b'.instL fun j => ⟦ls j⟧).subst (σ.extend rv) : T := by
        rw [Expr.inst_subst_lift]
        exact hsub
      exact hzeta.trans (hsub'.trans (hdefr T hsub.right))

/-! ### Step 2: `apply_step` -/

private theorem apply_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) :
    ∀ {vf va vr : Val} {st st' : Store},
      StoreInv E ℓ st →
      applyM kE ka ℓ (fuel + 1) vf va st = some (vr, st') →
      (∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {f a : Expr ζ ℓ n},
        E[Γ] ⊢ ok → Val.Rep E Γ vf f → Val.Rep E Γ va a →
        ∃ r : Expr ζ ℓ n, Val.Rep E Γ vr r ∧
          ∀ T, E[Γ] ⊢ .app f a : T → E[Γ] ⊢ .app f a ≡ r : T) ∧ StoreInv E ℓ st' := by
  intro vf va vr st st' hst happ
  cases vf with
  | sort _ | pi _ _ _ | lamType _ _ _ => simp [applyM] at happ
  | lam dom ρ body =>
    unfold applyM at happ
    refine ⟨?_, ih.eval_inv hst happ⟩
    intro n Γ f a hΓ hf ha
    cases hf with | @lam _ _ _ _ _ ls σ dom' body' hρ _ hdb =>
    obtain ⟨r, hr, hdefr⟩ := ih.eval hst hΓ hdb (hρ.push ha) happ
    refine ⟨r, hr, fun T ht => ?_⟩
    have hbeta := WHRed.beta_defeq hE hΓ ht
    have hright : E[Γ] ⊢ (body'.instL fun j => ⟦ls j⟧).subst (σ.extend a) : T := by
      rw [← Expr.inst_subst_lift]; exact hbeta.right
    have h1 := hdefr T hright
    exact hbeta.trans (by rw [Expr.inst_subst_lift]; exact h1)
  | neutral h sp =>
    simp only [applyM, Option.some.injEq, Prod.mk.injEq] at happ
    obtain ⟨rfl, rfl⟩ := happ
    refine ⟨?_, hst⟩
    intro n Γ f a hΓ hf ha
    cases hf with | neutral hhd hlen hsp =>
    refine ⟨.app (applySpine _ _) a,
      .neutral (sp' := a :: _) hhd (by simp [hlen]) (fun i hi => by
        cases i with
        | zero => exact ha
        | succ j => exact hsp j (by simpa using hi)),
      fun _ ht => ht⟩

/-! ### Step 3: `whnf_step` (with primary & auxiliary recursor helpers) -/

private abbrev whnfRecrPrimaryRun (kE : KEnv) (ka : KAccel) (ℓ fuel : Nat) (unfoldDelta : Bool) (depth pos s₀ : Nat)
    (fls : Array FLevel) (fl : FLevel) (vps vms vmins vis : Array Val) (vmaj : Val)
    (sp : List Val) (kI : KInductive) : StoreM Val := fun st0 =>
  let v := Val.neutral (.recr pos (.inl s₀) fls fl vps vms vmins vis vmaj) sp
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

private theorem whnfRecrPrimary_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {ℓ fuel depth pos s₀ : Nat} {unfoldDelta : Bool}
    {fls : Array FLevel} {fl : FLevel} {vps vms vmins vis : Array Val}
    {vmaj : Val} {sp : List Val} {kI : KInductive}
    (ih : FuelSound kE ka E ℓ fuel) :
    StorePres (StoreInv E ℓ) (whnfRecrPrimaryRun kE ka ℓ fuel unfoldDelta depth pos s₀ fls fl vps vms vmins vis vmaj sp kI) := by
  unfold whnfRecrPrimaryRun; store_pres ih
  all_goals
    refine ⟨fun w st st' hst hw => ?_⟩
    cases hci : mapMStore (evalM kE ka ℓ fuel · (VEnv.mk fls vps.toList.reverse)) _ st with
    | none => rw [hci] at hw; cases hw; exact hst
    | some pA =>
      rw [hci] at hw; dsimp only at hw
      have hsA := (StorePres.mapMStore fun _ => ih.eval_pres _ _).pres pA.1 st pA.2 hst hci
      cases hc : all2ArrStore (convM kE ka ℓ fuel depth) vis pA.1 pA.2 with | mk bOk sB =>
        rw [hc] at hw; dsimp only at hw
        have hsB := (ConvPres.all2ArrStore fun _ _ => ih.conv_pres _ _ _).pres bOk pA.2 sB hsA hc
        cases bOk with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hw; cases hw; exact hsB
        | true =>
          simp only [↓reduceIte] at hw
          first
          | (cases hw; exact hsB)
          | exact (by store_pres ih : StorePres (StoreInv E ℓ) _).pres w sB st' hsB hw

private theorem whnf_recr_primary_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n pos : Nat}
    {unfoldDelta : Bool} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {kI : KInductive} {s₀ : Fin ι.nsorts}
    {fls : Array FLevel} {fl : FLevel} {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {vps vms vmins vis : Array Val} {vmaj w : Val} {vsp : List Val}
    {ps' : Fin ι.nparams → Expr ζ ℓ n} {ms' : ι.SortIdx → Expr ζ ℓ n}
    {mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n}
    {is' : Fin (ι.nindices s₀) → Expr ζ ℓ n} {maj' : Expr ζ ℓ n}
    {sp' : List (Expr ζ ℓ n)} {st st' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl)
    (hps : vps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, Val.Rep E Γ (vps[p.val]'(hps.symm ▸ p.isLt)) (ps' p))
    (hms : vms.size = ι.motiveCount)
    (hdms : ∀ t : ι.SortIdx, Val.Rep E Γ (vms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) (ms' t))
    (hmins : vmins.size = ι.minorCount)
    (hdmins : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
      Val.Rep E Γ (vmins[ι.minorIdx t c]'(hmins.symm ▸ ι.minorIdx_lt t c)) (mins' t c))
    (his : vis.size = ι.nindices s₀)
    (hdis : ∀ i : Fin (ι.nindices s₀), Val.Rep E Γ (vis[i.val]'(his.symm ▸ i.isLt)) (is' i))
    (hdmaj : Val.Rep E Γ vmaj maj')
    (hlen : vsp.length = sp'.length)
    (hsp : ∀ (i : Nat) (h : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h)))
    (ht0 : ∃ T, E[Γ] ⊢ applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T)
    (hw : whnfRecrPrimaryRun kE ka ℓ fuel unfoldDelta n pos s₀.val fls fl vps vms vmins vis vmaj vsp kI st = some (w, st')) :
    ∃ r : Expr ζ ℓ n,
      Val.Rep E Γ w r ∧
      ∀ T, E[Γ] ⊢ applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
        E[Γ] ⊢ applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r : T := by
  have hvRep : Val.Rep E Γ (.neutral (.recr pos (.inl s₀.val) fls fl vps vms vmins vis vmaj) vsp)
      (applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp') :=
    .neutral (.recr hlu rfl hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj) hlen hsp
  obtain ⟨T0, hT0⟩ := ht0
  obtain ⟨Th, hrecTy⟩ := applySpine_head_typed hT0
  unfold whnfRecrPrimaryRun at hw
  split at hw
  · -- Primary K-like reduction (Theorem 2.9)
    rename_i hkCond
    simp only [Bool.and_eq_true, beq_iff_eq] at hkCond
    obtain ⟨hkFlag, hs0eq⟩ := hkCond
    have hs_eq : s₀ = ⟨0, by omega⟩ := Fin.ext hs0eq
    unfold KInductive.isK at hkFlag
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff_size_eq_zero] at hkFlag
    obtain ⟨⟨⟨hctSz1, _⟩, hlev0⟩, hct0⟩ := hkFlag
    have hs0_lt : 0 < kI.ctors.size := by omega
    simp only [Array.getElem?_eq_getElem hs0_lt, Bool.and_eq_true, beq_iff_eq] at hct0
    obtain ⟨hnc1, hc0Prop⟩ := hct0
    have hc0_lt_k : 0 < (kI.ctors[0]'hs0_lt).size := by omega
    simp only [Array.getElem?_eq_getElem hc0_lt_k, Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hc0Prop
    obtain ⟨hord0, hrec0⟩ := hc0Prop
    have hs0_sig : 0 < ι.nsorts := by rw [← hden.ctorsSize]; exact hs0_lt
    have hs_eq' : s₀ = ⟨0, hs0_sig⟩ := Fin.ext hs0eq
    subst hs_eq'
    have hc0_lt : 0 < ι.nctors ⟨0, hs0_sig⟩ := by rw [← hden.ctorsRow ⟨0, hs0_sig⟩, hnc1]; omega
    let c₀ : Fin (ι.nctors ⟨0, hs0_sig⟩) := ⟨0, hc0_lt⟩
    have hcden := hden.ctors ⟨0, hs0_sig⟩ c₀
    have hnf0 : (ι.ctors ⟨0, hs0_sig⟩ c₀).nfields = 0 := by rw [← hcden.ordinarySize]; exact hord0
    have hnr0 : (ι.ctors ⟨0, hs0_sig⟩ c₀).nrecFields = 0 := by rw [← hcden.recursiveSize]; exact hrec0
    simp only [Array.getElem?_eq_getElem hs0_lt, Option.bind_some, Array.getElem?_eq_getElem hc0_lt_k] at hw
    cases hci : mapMStore (evalM kE ka ℓ fuel · (VEnv.mk fls vps.toList.reverse))
        ((kI.ctors[0]'hs0_lt)[0]'hc0_lt_k).targetIndices st with
    | none => rw [hci] at hw; cases hw; exact ⟨_, hvRep, fun _ h => h⟩
    | some pA =>
      rw [hci] at hw; dsimp only at hw
      have hstA := (StorePres.mapMStore fun _ => ih.eval_pres _ _).pres _ _ _ hst hci
      cases hconvA : all2ArrStore (convM kE ka ℓ fuel n) vis pA.1 pA.2 with
      | mk eqOk stB =>
        rw [hconvA] at hw; dsimp only at hw
        have hstB := (ConvPres.all2ArrStore fun _ _ => ih.conv_pres _ _ _).pres _ _ _ hstA hconvA
        cases eqOk with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hw
          cases hw
          exact ⟨_, hvRep, fun _ h => h⟩
        | true =>
          simp only [↓reduceIte] at hw
          have hmi_eq : kI.minorIdx (.inl 0) 0 = ι.minorIdx (.inl ⟨0, hs0_sig⟩) c₀ :=
            hden.minorIdx_eq (.inl ⟨0, hs0_sig⟩) c₀
          have hmi_lt : kI.minorIdx (.inl 0) 0 < vmins.size := by
            rw [hmi_eq, hmins]; exact ι.minorIdx_lt (.inl ⟨0, hs0_sig⟩) c₀
          rw [Array.getElem?_eq_getElem hmi_lt] at hw; dsimp only at hw
          obtain ⟨v', s₂, hfold, hw'⟩ := storeM_bind_eq_some hw
          have hminRep : Val.Rep E Γ (vmins[kI.minorIdx (.inl 0) 0]'hmi_lt) (mins' (.inl ⟨0, hs0_sig⟩) c₀) := by
            simpa [hmi_eq] using hdmins (.inl ⟨0, hs0_sig⟩) c₀
          obtain ⟨hs₂, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hstB hΓ hminRep hlen hsp hfold
          have hB := hE.inductiveWF η
          have ⟨ps₁, _, _, is₁, _, _, hps₁, _, _, his₁, hmaj₁, _, _⟩ := Defeq.recr_inv hrecTy
          have hpsu p := hB.paramType_conv p hps₁
          have hisu i := hB.indexType_conv i hps₁ his₁
          have hlevEq : (E.get η).block.level{fun j => (⟦rls j⟧ : Level ℓ)} = .zero := by
            obtain ⟨rlI, hrlI, heqI⟩ := hden.level
            have h0 : (E.get η).block.level = .zero := by
              rw [← heqI]
              exact kLevelEq_sound (by rw [← hden.nlevelsEq]; exact hlev0) hrlI .zero
            rw [h0]; rfl
          have hindProp : E[Γ] ⊢ .ind η ⟨0, hs0_sig⟩ (fun j => ⟦rls j⟧) ps' is' : .prop := by
            have h2 : E[Γ] ⊢ .ind η ⟨0, hs0_sig⟩ (fun j => ⟦rls j⟧) ps₁ is₁ ≡
                .ind η ⟨0, hs0_sig⟩ (fun j => ⟦rls j⟧) ps' is' : .sort ((E.get η).block.level{fun j => ⟦rls j⟧}) :=
              Defeq.indDF hps₁ his₁
            rw [hlevEq] at h2; exact h2.right
          have hmajTy : E[Γ] ⊢ maj' : .ind η ⟨0, hs0_sig⟩ (fun j => ⟦rls j⟧) ps' is' :=
            (TypeEq.ofDefEq (Defeq.indDF hps₁ his₁)).conv (by simpa [Inductive.sortType_inl] using hmaj₁.right)
          have hρps : EnvRep E Γ (VEnv.mk fls vps.toList.reverse) rls
              (Fin.append ps' (fun f : Fin (ι.ctors ⟨0, hs0_sig⟩ c₀).nfields => absurd f.isLt (by omega))) := by
            refine .mk hls hdls (by simp [hps, hnf0]) fun idx hidx => ?_
            rw [List.getElem_reverse]
            have hv : (⟨ι.nparams + (ι.ctors ⟨0, hs0_sig⟩ c₀).nfields - 1 - idx, by omega⟩ :
                Var (ι.nparams + (ι.ctors ⟨0, hs0_sig⟩ c₀).nfields)) =
                Fin.castAdd _ ⟨ι.nparams - 1 - idx, by omega⟩ := Fin.ext (by simp; omega)
            rw [hv, Fin.append_left]
            simpa [hps, hnf0] using hdps ⟨ι.nparams - 1 - idx, by omega⟩
          obtain ⟨hctorIsSz, _, rctorIs, hrctorIs, hdefCtorIs⟩ :=
            eval_array_sound ih hst hΓ hcden.targetSize hcden.targetIndices hρps hci
          let fds0 : Fin (ι.ctors ⟨0, hs0_sig⟩ c₀).nfields → Expr ζ ℓ n := fun f => absurd f.isLt (by omega)
          let rec0 : Fin (ι.ctors ⟨0, hs0_sig⟩ c₀).nrecFields → Expr ζ ℓ n := fun f => absurd f.isLt (by omega)
          have hctorTy0 : E[Γ] ⊢ .ctor η ⟨0, hs0_sig⟩ c₀ (fun j => ⟦rls j⟧) ps' fds0 rec0 :
              .ind η ⟨0, hs0_sig⟩ (fun j => ⟦rls j⟧) ps' (fun i =>
                ((((E.get η).block.ctors ⟨0, hs0_sig⟩ c₀).targetIndices i).instL fun j => ⟦rls j⟧).subst
                  (Fin.append ps' fds0)) :=
            Defeq.ctorDF
              (fds₁ := fds0) (fds₂ := fds0) (recFds₁ := rec0) (recFds₂ := rec0)
              (fieldLevels := fun f => absurd f.isLt (by omega))
              (recFieldLevels := fun f => absurd f.isLt (by omega))
              hpsu (fun f => absurd f.isLt (by omega)) (fun f => absurd f.isLt (by omega))
              (fun f => absurd f.isLt (by omega)) (fun f => absurd f.isLt (by omega))
              (Defeq.indDF hpsu fun i =>
                (hB.targetIndex_congr ⟨0, hs0_sig⟩ c₀ i hpsu (fds₁ := fds0) (fds₂ := fds0)
                  (fun f => absurd f.isLt (by omega))).left)
          obtain ⟨_, _, hconvIdx⟩ := all2ArrStore_eq_true hstA
            (fun _ _ _ _ _ h1 h2 => ih.conv_inv h1 h2) hconvA
          have hisEq : ∀ i : Fin (ι.nindices ⟨0, hs0_sig⟩),
              E[Γ] ⊢ is' i ≡
                ((((E.get η).block.ctors ⟨0, hs0_sig⟩ c₀).targetIndices i).instL fun j => ⟦rls j⟧).subst
                  (Fin.append ps' fds0) :
                (E.get η).block.indexType (fun j => ⟦rls j⟧) ⟨0, hs0_sig⟩ ps' is' i := by
            intro i
            have hti := (hB.targetIndex_congr ⟨0, hs0_sig⟩ c₀ i hpsu (fds₁ := fds0) (fds₂ := fds0)
              (fun f => absurd f.isLt (by omega))).left
            have h1 := hdefCtorIs i _ hti
            obtain ⟨sc1, _, hsc1, _, hci'⟩ := hconvIdx i.val (by omega) (by omega)
            have hc := ih.conv hsc1 hΓ (hdis i) (hrctorIs i) (hisu i) h1.right hci'
            exact hc.trans (Defeq.retype hE hΓ h1.symm hc.right)
          have hctorTy : E[Γ] ⊢ .ctor η ⟨0, hs0_sig⟩ c₀ (fun j => ⟦rls j⟧) ps' fds0 rec0 :
              .ind η ⟨0, hs0_sig⟩ (fun j => ⟦rls j⟧) ps' is' :=
            (TypeEq.ofDefEq (Defeq.indDF hpsu hisEq)).symm.conv hctorTy0
          have hklike : ∀ {T}, E[Γ] ⊢ .recr η (.inl ⟨0, hs0_sig⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
              E[Γ] ⊢ .recr η (.inl ⟨0, hs0_sig⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡ mins' (.inl ⟨0, hs0_sig⟩) c₀ : T := by
            intro T hT
            have hkl' := WHRed.klike_defeq hE hΓ hindProp hmajTy hctorTy hT
            have hiota0 : (E.get η).block.iotaRhs η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' ⟨0, hs0_sig⟩ c₀ fds0 rec0 = mins' (.inl ⟨0, hs0_sig⟩) c₀ := by
              unfold Inductive.iotaRhs
              rw [expr_apps_zero_eq hnr0, expr_apps_zero_eq hnr0, expr_apps_zero_eq hnf0]
            rwa [hiota0] at hkl'
          have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.recr η (.inl ⟨0, hs0_sig⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
              E[Γ] ⊢ applySpine (.recr η (.inl ⟨0, hs0_sig⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r' : T := fun T hT =>
            have h1 := applySpine_head_defeq hE hΓ (fun h => hklike h) hT
            h1.trans (hdefr' T h1.right)
          obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₂ hΓ hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw'
          exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
  · -- Non-K-like: WHNF the major premise
      obtain ⟨majV, s₂, hmajW, hw⟩ := storeM_bind_eq_some hw
      have hst2 := ih.whnf_inv hst hmajW
      have hmajTy0 : ∃ Tm, E[Γ] ⊢ maj' : Tm := by
        have ⟨_, _, _, _, _, _, _, _, _, _, hm, _, _⟩ := Defeq.recr_inv hrecTy
        exact ⟨_, hm.right⟩
      obtain ⟨rmaj, hrmaj0, hdefmaj⟩ := ih.whnf hst hΓ hdmaj hmajTy0 hmajW
      let majV' := match majV with
        | .neutral (.natLit np num) [] =>
          if np == pos && s₀.val == 0 then natLitExpand1 np num else majV
        | _ => majV
      have hrmaj : Val.Rep E Γ majV' rmaj := by
        dsimp only [majV']
        split
        · rename_i np num
          by_cases hc : (np == pos && s₀.val == 0) = true
          · simp only [hc, ↓reduceIte]
            cases hrmaj0 with | @neutral _ _ _ sp0 hhd0 hlen0 _ =>
            cases sp0 with | cons _ _ => simp at hlen0 | nil =>
            cases hhd0 with | natLit hluN =>
            exact natLitExpand1_rep hluN num
          · simp only [hc]; exact hrmaj0
        · exact hrmaj0
      have hrecMaj : ∀ {T}, E[Γ] ⊢ .recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
          E[Γ] ⊢ .recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡
            .recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' rmaj : T := fun hT =>
        (Frame.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is').plug_defeq hE hΓ
          (fun hm => hdefmaj _ hm) hT
      dsimp only [majV'] at hrmaj
      dsimp only at hw
      generalize hmV : (match majV with
        | .neutral (.natLit np num) [] =>
          if (np == pos && s₀.val == 0) = true then natLitExpand1 np num else majV
        | _ => majV) = mV at hw hrmaj
      split at hw
      · -- Primary ι reduction on constructor major premise
        rename_i pos' s' c' fls₂ vps₂ vfds vrec
        split at hw; swap
        · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i hmatch
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        obtain ⟨hpeq, hseq⟩ := hmatch
        subst pos'; subst s'
        cases hrmaj with | @neutral _ _ _ spM hhd hlen_m _ =>
        cases spM with | cons _ _ => simp at hlen_m | nil =>
        cases hhd with | @ctor _ _ _ _ _ _ _ _ _ _ _ hs' hc' fdsC recC hlu' hls₂ hdls₂ hps₂ hdps₂ hfds₂ hdfds₂ hrec₂ hdrec₂ =>
        have hpair := Option.some.inj (hlu'.symm.trans hlu)
        cases hpair
        have hs_lt : s₀.val < kI.ctors.size := by rw [hden.ctorsSize]; exact s₀.isLt
        have hc_lt : c' < (kI.ctors[s₀.val]'hs_lt).size := by rw [hden.ctorsRow s₀]; exact hc'
        have hmi_eq : kI.minorIdx (.inl s₀.val) c' = ι.minorIdx (.inl s₀) ⟨c', hc'⟩ :=
          hden.minorIdx_eq (.inl s₀) ⟨c', hc'⟩
        have hmi_lt : kI.minorIdx (.inl s₀.val) c' < vmins.size := by
          rw [hmi_eq, hmins]; exact ι.minorIdx_lt (.inl s₀) ⟨c', hc'⟩
        simp only [Array.getElem?_eq_getElem hs_lt, Option.bind_some,
          Array.getElem?_eq_getElem hc_lt, Array.getElem?_eq_getElem hmi_lt] at hw
        split at hw; swap
        · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
        have hcden := hden.ctors s₀ ⟨c', hc'⟩
        obtain ⟨ihs, s₃, hihs, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨r1, s₄, hr1, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨r2, s₅, hr2, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨r3, s₆, hr3, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨v', s₇, hfold, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨hs₃, hihsSz, hihsGet⟩ := mapMStore_eq_some hst2 (fun idx _ sa sb hsa hstep => by
          split at hstep
          · obtain ⟨_, sc, h1, h2⟩ := storeM_bind_eq_some hstep
            obtain ⟨_, rfl⟩ := storeM_pure_eq_some h2
            exact (StorePres.mapMStore fun _ => ih.eval_pres _ _).pres _ _ _ hsa h1
          · exact ih.eval_inv hsa hstep) hihs
        have hihsSz' : ihs.size = (ι.ctors s₀ ⟨c', hc'⟩).nrecFields := by
          simpa [hcden.recursiveSize] using hihsSz
        have hallIhs : ∀ r : Fin (ι.ctors s₀ ⟨c', hc'⟩).nrecFields,
            ∃ ri : Expr ζ ℓ n,
              Val.Rep E Γ (ihs[r.val]'(hihsSz'.symm ▸ r.isLt)) ri ∧
              ∀ T, E[Γ] ⊢ (((E.get η).block.ctors s₀ ⟨c', hc'⟩).recursive r).iotaIH
                η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' (Fin.append ps' fdsC) (recC r) : T →
                E[Γ] ⊢ (((E.get η).block.ctors s₀ ⟨c', hc'⟩).recursive r).iotaIH
                  η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' (Fin.append ps' fdsC) (recC r) ≡ ri : T := by
          intro r
          have hr_lt : r.val < ((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive.size := by
            rw [hcden.recursiveSize]; exact r.isLt
          obtain ⟨sa, _, hsa, _, hstep_r⟩ := hihsGet r.val (by simpa using hr_lt) (hihsSz'.symm ▸ r.isLt)
          simp only [Array.getElem_ofFn, Fin.getElem_fin] at hstep_r
          have hrfden := hcden.recursive r
          have hr_get : vrec[r.val]! = vrec[r.val]'(hrec₂.symm ▸ r.isLt) :=
            getElem!_pos vrec r.val (hrec₂.symm ▸ r.isLt)
          rw [hr_get] at hstep_r
          split at hstep_r
          · rename_i hempty
            simp only [Array.isEmpty_iff_size_eq_zero] at hempty
            have har0 : (ι.ctors s₀ ⟨c', hc'⟩).recursiveArity r = 0 := by
              have hsz := hrfden.tele.size
              rw [hempty] at hsz; omega
            obtain ⟨ihIs, sb, hmapIs, hpure⟩ := storeM_bind_eq_some hstep_r
            obtain ⟨hihEq, _⟩ := storeM_pure_eq_some hpure
            have hρfds := EnvRep.of_reverse_append hls hdls hps hdps hfds₂ hdfds₂
            have hrfEqK : ι.nparams + (ι.ctors s₀ ⟨c', hc'⟩).nfields + (ι.ctors s₀ ⟨c', hc'⟩).recursiveArity r =
                ι.nparams + (ι.ctors s₀ ⟨c', hc'⟩).nfields := by omega
            have hrfIdxDen : ∀ i : Fin (ι.allNindices ((ι.ctors s₀ ⟨c', hc'⟩).recursiveTarget r)),
                KExpr.Denotes E ι.nlevels (ι.nparams + (ι.ctors s₀ ⟨c', hc'⟩).nfields)
                  ((((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive[r.val]'hr_lt).indices[i.val]'(
                    hrfden.indicesSize.symm ▸ i.isLt))
                  (exprCast hrfEqK (((((E.get η).block.ctors s₀ ⟨c', hc'⟩).recursive r).indices i).instSelf η)) := fun i =>
              (hrfden.indices i).heqCast hrfEqK (exprCast_heq hrfEqK _).symm
            obtain ⟨hihIsSz, _, rihIs, hrihIs, hdefIhIs⟩ :=
              eval_array_sound ih hsa hΓ hrfden.indicesSize hrfIdxDen hρfds hmapIs
            refine ⟨.recr η ((ι.ctors s₀ ⟨c', hc'⟩).recursiveTarget r)
                (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' rihIs (recC r),
              ?_, fun T hT => ?_⟩
            · rw [hihEq]
              exact .neutral (sp' := []) (.recr hlu hrfden.targetEq hls hdls hdl hps hdps hms hdms
                hmins hdmins hihIsSz hrihIs (hdrec₂ r)) rfl (fun _ hi => absurd hi (by simp))
            · have hih_eq := recField_iotaIH_zero (((E.get η).block.ctors s₀ ⟨c', hc'⟩).recursive r) har0 hrfEqK
                (η := η) (ls := fun j => ⟦rls j⟧) (l := ⟦rl⟧) (ps := ps') (ms := ms') (mins := mins')
                (σ := Fin.append ps' fdsC) (r := recC r)
              rw [hih_eq] at hT ⊢
              have hB := hE.inductiveWF η
              have ⟨ps₁, ms₁, mins₁, is₁, maj₁, hallowed, hps₁, hms₁, hmins₁, his₁, hmaj₁, hres₁, hT₁⟩ :=
                Defeq.recr_inv hT
              have his₂ := fun i => (his₁ i).trans (hdefIhIs i _ (his₁ i).right)
              have hres₂ := hB.motiveResult_congr _ hΓ hps₁ (hms₁ _) his₂ hmaj₁
              exact hT₁.symm.conv
                ((Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₁ hmaj₁ hres₁).symm.trans
                  (Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₂ hmaj₁ hres₂))
          · have hihEnv := EnvRep.of_ihEnv hls hdls hdl hms hdms hmins hdmins (hdrec₂ r)
              hps hdps hfds₂ hdfds₂
            have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
            obtain ⟨ihE', hihDen, hihEq⟩ := mkRecIHExpr_spec hlu
              hrfden.tele hrfden.indicesSize hrfden.indices
              (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' fdsC (recC r)
            have hihDen' : KExpr.Denotes E (ι.nlevels + 1) _
                (mkRecIHExpr pos kI.nlevels kI.params.size vms.size vmins.size vfds.size
                  (((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive[r.val]'hr_lt).target
                  (((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive[r.val]'hr_lt).tele
                  (((kI.ctors[s₀.val]'hs_lt)[c']'hc_lt).recursive[r.val]'hr_lt).indices) ihE' := by
              simpa [hden.nlevelsEq, hnp, hms, hmins, hfds₂, hrfden.targetEq] using hihDen
            obtain ⟨ri, hri, hdefri⟩ := ih.eval hsa hΓ hihDen' hihEnv hstep_r
            refine ⟨ri, hri, fun T hT => ?_⟩
            have hs1 : (fun j => (⟦snocFn rls rl j⟧ : Level ℓ)) =
                snocFn (fun j => ⟦rls j⟧) ⟦rl⟧ := by
              funext j; cases j using Fin.lastCases <;> simp [snocFn]
            rw [hs1, hihEq] at hdefri
            exact hdefri T hT
        choose rihs hrihs hdefihs using hallIhs
        have hminRep : Val.Rep E Γ (vmins[kI.minorIdx (.inl s₀.val) c']'hmi_lt)
            (mins' (.inl s₀) ⟨c', hc'⟩) := by
          simpa [hmi_eq] using hdmins (.inl s₀) ⟨c', hc'⟩
        obtain ⟨hs₄, e1, he1, hdef1⟩ := array_foldlM_apply_sound hE ih hs₃ hΓ hminRep hfds₂ hdfds₂ hr1
        obtain ⟨hs₅, e2, he2, hdef2⟩ := array_foldlM_apply_sound hE ih hs₄ hΓ he1 hrec₂ hdrec₂ hr2
        obtain ⟨hs₆, e3, he3, hdef3⟩ := array_foldlM_apply_sound hE ih hs₅ hΓ he2 hihsSz' hrihs hr3
        obtain ⟨hs₇, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hs₆ hΓ he3 hlen hsp hfold
        have hheadRed : ∀ {T}, E[Γ] ⊢ .recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
            E[Γ] ⊢ .recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡ e3 : T := by
          intro T hT
          have h1 := hrecMaj hT
          have h2 := WHRed.iota_defeq hE hΓ h1.right
          have h3 := apps_congr_defeq hE hΓ
            (fun h => apps_congr_defeq hE hΓ (fun h' => hdef1 _ h') (fun _ {_} h' => h') h)
            (fun i {_} h => hdefihs i _ h) h2.right
          have h4 := apps_congr_defeq hE hΓ (fun h => hdef2 _ h) (fun _ {_} h => h) h3.right
          exact h1.trans (h2.trans (h3.trans (h4.trans (hdef3 T h4.right))))
        have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
            E[Γ] ⊢ applySpine (.recr η (.inl s₀) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r' : T := fun T hT =>
          have h1 := applySpine_head_defeq hE hΓ (fun h => hheadRed h) hT
          h1.trans (hdefr' T h1.right)
        obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₇ hΓ hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
        exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
      · -- Primary structure η reduction (removable check #10)
        split at hw; swap
        · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i hstCond
        simp only [Bool.and_eq_true, beq_iff_eq] at hstCond
        obtain ⟨⟨hist, hs0eq⟩, _⟩ := hstCond
        obtain ⟨hs0, hc0, hstS⟩ := KInductive.isStructure_sound hden hist
        have hs_eq : s₀ = ⟨0, hs0⟩ := Fin.ext hs0eq
        subst hs_eq
        have hct0 : 0 < kI.ctors.size := by rw [hden.ctorsSize]; exact hs0
        have hc0' : 0 < (kI.ctors[0]'hct0).size := by rw [hden.ctorsRow ⟨0, hs0⟩]; exact hc0
        have hmi_eq : kI.minorIdx (.inl 0) 0 = ι.minorIdx (.inl ⟨0, hs0⟩) ⟨0, hc0⟩ :=
          hden.minorIdx_eq (.inl ⟨0, hs0⟩) ⟨0, hc0⟩
        have hmi0 : 0 < vmins.size := by
          have := ι.minorIdx_lt (.inl ⟨0, hs0⟩) ⟨0, hc0⟩
          simp only [IndSig.minorIdx, IndSig.primaryMinorOffset] at this; omega
        simp only [Array.getElem?_eq_getElem hct0, Option.bind_some,
          Array.getElem?_eq_getElem hc0', Array.getElem?_eq_getElem hmi0] at hw
        obtain ⟨r1, s₃, hr1, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨v', s₄, hfold, hw⟩ := storeM_bind_eq_some hw
        have hcden := hden.ctors ⟨0, hs0⟩ ⟨0, hc0⟩
        have hminRep : Val.Rep E Γ (vmins[0]'hmi0) (mins' (.inl ⟨0, hs0⟩) ⟨0, hc0⟩) := by
          have := hdmins (.inl ⟨0, hs0⟩) ⟨0, hc0⟩
          simpa [IndSig.minorIdx, IndSig.primaryMinorOffset] using this
        let projs := Array.ofFn fun f : Fin (kI.ctors[0][0]).ordinary.size =>
          Val.neutral (.structProj pos 0 f.val fls vps mV) []
        have hprojsSz : projs.size = (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nfields := by
          simp [projs, hcden.ordinarySize]
        have hprojsRep : ∀ f : Fin (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nfields,
            Val.Rep E Γ (projs[f.val]'(hprojsSz.symm ▸ f.isLt))
              (hstS.projTerm η (fun j => ⟦rls j⟧) ps' f rmaj) := by
          intro f
          simp only [projs, Array.getElem_ofFn]
          exact .neutral (sp' := []) (.structProj hs0 hstS f.isLt hlu hls hdls hps hdps hrmaj) rfl
            (fun _ hi => absurd hi (by simp))
        obtain ⟨hs₃, e1, he1, hdef1⟩ := array_foldlM_apply_sound hE ih hst2 hΓ hminRep hprojsSz hprojsRep hr1
        obtain ⟨hs₄, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hs₃ hΓ he1 hlen hsp hfold
        have hheadRed : ∀ {T}, E[Γ] ⊢ .recr η (.inl ⟨0, hs0⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
            E[Γ] ⊢ .recr η (.inl ⟨0, hs0⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡ e1 : T := by
          intro T hT
          have h1 := hrecMaj hT
          have h2 := WHRed.structIota_defeq hstS hE hΓ h1.right
          have hnr0 : (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nrecFields = 0 :=
            Fin.eq_zero_of_isEmpty hstS.no_recursive
          have hiota_eq : (E.get η).block.iotaRhs η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' ⟨0, hs0⟩ ⟨0, hc0⟩
              (fun f => hstS.projTerm η (fun j => ⟦rls j⟧) ps' f rmaj) hstS.recursive =
              (mins' (.inl ⟨0, hs0⟩) ⟨0, hc0⟩).apps
                (fun f => hstS.projTerm η (fun j => ⟦rls j⟧) ps' f rmaj) := by
            unfold Inductive.iotaRhs
            rw [expr_apps_zero_eq hnr0, expr_apps_zero_eq hnr0]
          rw [hiota_eq] at h2
          exact h1.trans (h2.trans (hdef1 T h2.right))
        have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.recr η (.inl ⟨0, hs0⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
            E[Γ] ⊢ applySpine (.recr η (.inl ⟨0, hs0⟩) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r' : T := fun T hT =>
          have h1 := applySpine_head_defeq hE hΓ (fun h => hheadRed h) hT
          h1.trans (hdefr' T h1.right)
        obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₄ hΓ hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
        exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩

private abbrev whnfRecrAuxRun (kE : KEnv) (ka : KAccel) (ℓ fuel : Nat) (unfoldDelta : Bool) (depth pos a : Nat)
    (fls : Array FLevel) (fl : FLevel) (vps vms vmins vis : Array Val) (vmaj : Val)
    (sp : List Val) (kI : KInductive) (kaux : KAuxSort) (kIa : KInductive) : StoreM Val := fun st0 =>
  let v := Val.neutral (.recr pos (.inr a) fls fl vps vms vmins vis vmaj) sp
  let (kHit?, st1) : Option Val × Store :=
    match kIa.ctors[kaux.sort]? with
    | some ctors =>
      if ctors.size == 1 then
        let kcA := ctors[0]!
        match kaux.ctors[0]? with
        | some kac =>
          let auxLs := kaux.levels.map (fun l : FLevel => l.inst fls)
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

private theorem whnfRecrAux_kHit_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {ℓ fuel depth a : Nat} {fls : Array FLevel} {vps vmins vis : Array Val}
    {kI : KInductive} {kaux : KAuxSort} {kIa : KInductive}
    {st0 st1 : Store} {kHit? : Option Val}
    (ih : FuelSound kE ka E ℓ fuel) (hst0 : StoreInv E ℓ st0)
    (h : (match kIa.ctors[kaux.sort]? with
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
      | none => (none, st0)) = (kHit?, st1)) :
    StoreInv E ℓ st1 := by
  split at h; swap; · cases h; exact hst0
  rename_i ctors _
  split at h; swap; · cases h; exact hst0
  split at h; swap; · cases h; exact hst0
  rename_i kac _
  dsimp only at h
  by_cases hcond : (ctors[0]!.ordinary.isEmpty && ctors[0]!.recursive.isEmpty && kac.ihFieldPos.isEmpty &&
      kLevelEq ℓ (kIa.level.inst (kaux.levels.map (fun l : FLevel => l.inst fls))) .zero) = true
  · simp only [hcond, ↓reduceIte] at h
    cases hvp : mapMStore (evalM kE ka ℓ fuel · (VEnv.mk fls vps.toList.reverse)) kaux.params st0 with
    | none => rw [hvp] at h; cases h; exact hst0
    | some pA =>
      rw [hvp] at h; dsimp only at h
      have hstA := (StorePres.mapMStore fun _ => ih.eval_pres _ _).pres pA.1 st0 pA.2 hst0 hvp
      cases hci : mapMStore (evalM kE ka ℓ fuel · (VEnv.mk (kaux.levels.map (fun l : FLevel => l.inst fls)) pA.1.toList.reverse))
          _ pA.2 with
      | none => rw [hci] at h; cases h; exact hstA
      | some pB =>
        rw [hci] at h; dsimp only at h
        have hstB := (StorePres.mapMStore fun _ => ih.eval_pres _ _).pres pB.1 pA.2 pB.2 hstA hci
        cases hc : all2ArrStore (convM kE ka ℓ fuel depth) vis pB.1 pB.2 with
        | mk b stC =>
          rw [hc] at h; dsimp only at h
          have hstC := (ConvPres.all2ArrStore fun _ _ => ih.conv_pres _ _ _).pres b pB.2 stC hstB hc
          split at h <;> (cases h; exact hstC)
  · simp only [hcond] at h; cases h; exact hst0

private theorem whnfRecrAux_pres {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {ℓ fuel depth pos a : Nat} {unfoldDelta : Bool}
    {fls : Array FLevel} {fl : FLevel} {vps vms vmins vis : Array Val}
    {vmaj : Val} {sp : List Val} {kI : KInductive} {kaux : KAuxSort} {kIa : KInductive}
    (ih : FuelSound kE ka E ℓ fuel) :
    StorePres (StoreInv E ℓ) (whnfRecrAuxRun kE ka ℓ fuel unfoldDelta depth pos a fls fl vps vms vmins vis vmaj sp kI kaux kIa) := by
  refine ⟨fun w st st' hst hw => ?_⟩
  unfold whnfRecrAuxRun at hw
  cases hk : (match kIa.ctors[kaux.sort]? with
    | some ctors =>
      if ctors.size == 1 then
        let kcA := ctors[0]!
        match kaux.ctors[0]? with
        | some kac =>
          let auxLs := kaux.levels.map (fun l : FLevel => l.inst fls)
          if kcA.ordinary.isEmpty && kcA.recursive.isEmpty &&
              kac.ihFieldPos.isEmpty &&
              kLevelEq ℓ (kIa.level.inst auxLs) .zero then
            match mapMStore (evalM kE ka ℓ fuel · (VEnv.mk fls vps.toList.reverse))
                kaux.params st with
            | some (vauxPs, stA) =>
              match mapMStore (evalM kE ka ℓ fuel · (VEnv.mk auxLs vauxPs.toList.reverse))
                  kcA.targetIndices stA with
              | some (ctorIs, stB) =>
                let (eqOk, stC) := all2ArrStore (convM kE ka ℓ fuel depth) vis ctorIs stB
                if eqOk then (vmins[kI.minorIdx (.inr a) 0]?, stC)
                else (none, stC)
              | none => (none, stA)
            | none => (none, st)
          else (none, st)
        | none => (none, st)
      else (none, st)
    | none => (none, st)) with
  | mk kHit? st1 =>
    rw [hk] at hw; dsimp only at hw
    have hst1 := whnfRecrAux_kHit_inv ih hst hk
    cases kHit? with
    | some vmin =>
      dsimp only at hw
      exact (by store_pres ih : StorePres (StoreInv E ℓ) _).pres w st1 st' hst1 hw
    | none =>
      dsimp only at hw
      exact (by store_pres ih : StorePres (StoreInv E ℓ) _).pres w st1 st' hst1 hw

private theorem whnf_recr_aux_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n pos : Nat}
    {unfoldDelta : Bool} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {kI : KInductive} {a : Fin ι.nnested} {kIa : KInductive}
    {fls : Array FLevel} {fl : FLevel} {rls : Fin ι.nlevels → RawLevel ℓ} {rl : RawLevel ℓ}
    {vps vms vmins vis : Array Val} {vmaj w : Val} {vsp : List Val}
    {ps' : Fin ι.nparams → Expr ζ ℓ n} {ms' : ι.SortIdx → Expr ζ ℓ n}
    {mins' : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ n}
    {is' : Fin (ι.auxNindices a) → Expr ζ ℓ n} {maj' : Expr ζ ℓ n}
    {sp' : List (Expr ζ ℓ n)} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hlu : ζ.lookup pos = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (ha_lt : a.val < kI.auxSorts.size)
    (hkIa : kE[(kI.auxSorts[a.val]'ha_lt).containerPos]? = some (.inductive kIa))
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hdl : FLevel.Denotes fl rl)
    (hps : vps.size = ι.nparams)
    (hdps : ∀ p : Fin ι.nparams, Val.Rep E Γ (vps[p.val]'(hps.symm ▸ p.isLt)) (ps' p))
    (hms : vms.size = ι.motiveCount)
    (hdms : ∀ t : ι.SortIdx, Val.Rep E Γ (vms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) (ms' t))
    (hmins : vmins.size = ι.minorCount)
    (hdmins : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
      Val.Rep E Γ (vmins[ι.minorIdx t c]'(hmins.symm ▸ ι.minorIdx_lt t c)) (mins' t c))
    (his : vis.size = ι.auxNindices a)
    (hdis : ∀ i : Fin (ι.auxNindices a), Val.Rep E Γ (vis[i.val]'(his.symm ▸ i.isLt)) (is' i))
    (hdmaj : Val.Rep E Γ vmaj maj')
    (hlen : vsp.length = sp'.length)
    (hsp : ∀ (i : Nat) (h : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h)))
    (ht0 : ∃ T, E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T)
    (hw : whnfRecrAuxRun kE ka ℓ fuel unfoldDelta n pos a.val fls fl vps vms vmins vis vmaj vsp kI
      (kI.auxSorts[a.val]'ha_lt) kIa st = some (w, st')) :
    ∃ r : Expr ζ ℓ n,
      Val.Rep E Γ w r ∧
      ∀ T, E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
        E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r : T := by
  have hvRep : Val.Rep E Γ (.neutral (.recr pos (.inr a.val) fls fl vps vms vmins vis vmaj) vsp)
      (applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp') :=
    .neutral (.recr hlu rfl hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj) hlen hsp
  obtain ⟨T0, hT0⟩ := ht0
  obtain ⟨Th, hrecTy⟩ := applySpine_head_typed hT0
  have hauxden := hden.auxSorts a
  let aux := (E.get η).block.auxSorts a
  obtain ⟨kIa', hkIa', hkIa_den⟩ := hkE.getInd_of_lookup hauxden.containerLookup
  have hkIa_eq : kIa' = kIa := by
    have h1 := Option.some.inj (hkIa'.symm.trans hkIa)
    cases h1; rfl
  subst hkIa_eq
  unfold whnfRecrAuxRun at hw
  cases hkl : (match kIa'.ctors[(kI.auxSorts[a.val]'ha_lt).sort]? with
    | some ctors =>
      if ctors.size == 1 then
        let kcA := ctors[0]!
        match (kI.auxSorts[a.val]'ha_lt).ctors[0]? with
        | some kac =>
          let auxLs := (kI.auxSorts[a.val]'ha_lt).levels.map (fun l : FLevel => l.inst fls)
          if kcA.ordinary.isEmpty && kcA.recursive.isEmpty &&
              kac.ihFieldPos.isEmpty &&
              kLevelEq ℓ (kIa'.level.inst auxLs) .zero then
            match mapMStore (evalM kE ka ℓ fuel · (VEnv.mk fls vps.toList.reverse))
                (kI.auxSorts[a.val]'ha_lt).params st with
            | some (vauxPs, stA) =>
              match mapMStore (evalM kE ka ℓ fuel · (VEnv.mk auxLs vauxPs.toList.reverse))
                  kcA.targetIndices stA with
              | some (ctorIs, stB) =>
                let (eqOk, stC) := all2ArrStore (convM kE ka ℓ fuel n) vis ctorIs stB
                if eqOk then (vmins[kI.minorIdx (.inr a.val) 0]?, stC)
                else (none, stC)
              | none => (none, stA)
            | none => (none, st)
          else (none, st)
        | none => (none, st)
      else (none, st)
    | none => (none, st)) with
  | mk kHit? st1 =>
    rw [hkl] at hw; dsimp only at hw
    have hst1 := whnfRecrAux_kHit_inv ih hst hkl
    cases kHit? with
    | some vmin =>
      -- Auxiliary K-like reduction (Theorem 2.9)
      have hcs : (kI.auxSorts[a.val]'ha_lt).sort < kIa'.ctors.size := by
        rw [hkIa_den.ctorsSize, hauxden.sortEq]; exact aux.sort.isLt
      simp only [Array.getElem?_eq_getElem hcs] at hkl
      split at hkl; swap; cases hkl
      rename_i hnc1
      simp only [beq_iff_eq] at hnc1
      have hsort_row : (kIa'.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs).size = ι.auxNctors a := by
        have h1 : kIa'.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs =
            kIa'.ctors[aux.sort.val]'(hkIa_den.ctorsSize.symm ▸ aux.sort.isLt) := by
          congr 1; exact hauxden.sortEq
        rw [h1, hkIa_den.ctorsRow aux.sort, aux.nctors_eq]
      have hc0_lt : 0 < ι.auxNctors a := by rw [← hsort_row, hnc1]; omega
      let c₀ : Fin (ι.auxNctors a) := ⟨0, hc0_lt⟩
      let c₀' : Fin (aux.containerSig.nctors aux.sort) := c₀.cast aux.nctors_eq.symm
      have hkcA_pos : (kIa'.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs)[0]! =
          (kIa'.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs)[0]'(by omega) :=
        getElem!_pos _ 0 (by omega)
      have hkcA_eq : (kIa'.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs)[0]'(by omega) =
          (kIa'.ctors[aux.sort.val]'(hkIa_den.ctorsSize.symm ▸ aux.sort.isLt))[c₀'.val]'(
            (hkIa_den.ctorsRow aux.sort).symm ▸ c₀'.isLt) := by
        simp only [c₀', c₀, Fin.val_cast]; congr 2; exact hauxden.sortEq
      have hkcAden : KCtor.Denotes E aux.head
          ((kIa'.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs)[0]'(by omega))
          ((E.get aux.head).block.ctors aux.sort c₀') := by
        rw [hkcA_eq]; exact hkIa_den.ctors aux.sort c₀'
      have hac0_lt : 0 < (kI.auxSorts[a.val]'ha_lt).ctors.size := by rw [hauxden.ctorsSize]; exact hc0_lt
      have hacden := hauxden.ctors c₀
      rw [hkcA_pos, Array.getElem?_eq_getElem hac0_lt] at hkl
      dsimp only at hkl
      split at hkl; swap; cases hkl
      rename_i hcond
      simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hcond
      obtain ⟨⟨⟨hord0, hrec0⟩, hih0⟩, hlev0⟩ := hcond
      have harity_eq := aux.ctorArity_eq c₀
      have hnf0 : (ι.auxCtors a c₀).ctorNfields = 0 := by rw [← harity_eq.1, ← hkcAden.ordinarySize]; exact hord0
      have hnr0 : (ι.auxCtors a c₀).ctorNrecFields = 0 := by rw [← harity_eq.2, ← hkcAden.recursiveSize]; exact hrec0
      have hnih0 : (ι.auxCtors a c₀).nIhs = 0 := by rw [← hacden.ihFieldPosSize]; exact hih0
      cases hvp : mapMStore (evalM kE ka ℓ fuel · (VEnv.mk fls vps.toList.reverse))
          (kI.auxSorts[a.val]'ha_lt).params st with
      | none => rw [hvp] at hkl; cases hkl
      | some pA =>
        rw [hvp] at hkl; dsimp only at hkl
        cases hci : mapMStore
            (evalM kE ka ℓ fuel · (VEnv.mk ((kI.auxSorts[a.val]'ha_lt).levels.map (·.inst fls)) pA.1.toList.reverse))
            ((kIa'.ctors[(kI.auxSorts[a.val]'ha_lt).sort]'hcs)[0]'(by omega)).targetIndices pA.2 with
        | none => rw [hci] at hkl; cases hkl
        | some pB =>
          rw [hci] at hkl; dsimp only at hkl
          cases hconvB : all2ArrStore (convM kE ka ℓ fuel n) vis pB.1 pB.2 with
          | mk eqOk stC =>
            rw [hconvB] at hkl; dsimp only at hkl
            cases eqOk with
            | false => simp at hkl
            | true =>
              simp only [↓reduceIte] at hkl
              have hmi_eq : kI.minorIdx (.inr a.val) 0 = ι.minorIdx (.inr a) c₀ :=
                hden.minorIdx_eq (.inr a) c₀
              have hmi_lt : kI.minorIdx (.inr a.val) 0 < vmins.size := by
                rw [hmi_eq, hmins]; exact ι.minorIdx_lt (.inr a) c₀
              rw [Array.getElem?_eq_getElem hmi_lt] at hkl
              simp only [Prod.mk.injEq, Option.some.injEq] at hkl
              obtain ⟨rfl, rfl⟩ := hkl
              obtain ⟨v', s₂, hfold, hw'⟩ := storeM_bind_eq_some hw
              have hminRep : Val.Rep E Γ (vmins[kI.minorIdx (.inr a.val) 0]'hmi_lt) (mins' (.inr a) c₀) := by
                simpa [hmi_eq] using hdmins (.inr a) c₀
              obtain ⟨hs₂, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hst1 hΓ hminRep hlen hsp hfold
              have hB := hE.inductiveWF η
              have hB_a := hB.auxInductiveWF a
              have ⟨ps₁, _, _, is₁, _, _, hps₁, _, _, his₁, hmaj₁, _, _⟩ := Defeq.recr_inv hrecTy
              have hpsu p := hB.paramType_conv p hps₁
              have hauxPs q := hB.auxParams_typed a q hpsu
              have hauxIs i := hB_a.indexType_conv i (hB.auxParams_congr a · hps₁) (fun k => his₁ (k.cast aux.nindices_eq))
              choose rlsAux hrlsAux hrlAuxEq using hauxden.levels
              have hauxLs_eq : (E.get η).block.auxLevels a (fun j => ⟦rls j⟧) =
                  fun q => (⟦(rlsAux q).inst rls⟧ : Level ℓ) := by
                funext q
                unfold Inductive.auxLevels
                rw [← hrlAuxEq q, ← Level.mk_inst]; rfl
              have hlevEq : (E.get aux.head).block.level{(E.get η).block.auxLevels a (fun j => ⟦rls j⟧)} = .zero := by
                obtain ⟨rlIa, hrlIa, heqIa⟩ := hkIa_den.level
                rw [← heqIa, hauxLs_eq, ← Level.mk_inst]
                exact kLevelEq_sound hlev0
                  (hrlIa.inst (by simp [hauxden.levelsSize]) (envRep_inst_levels hauxden.levelsSize hrlsAux hls hdls))
                  .zero
              have hsortEq : E[Γ] ⊢ (E.get η).block.sortType η (.inr a) (fun j => ⟦rls j⟧) ps₁ is₁ ≡
                  (E.get η).block.sortType η (.inr a) (fun j => ⟦rls j⟧) ps' is' :
                  .sort ((E.get aux.head).block.level{(E.get η).block.auxLevels a (fun j => ⟦rls j⟧)}) := by
                rw [Inductive.sortType_inr, Inductive.sortType_inr]
                exact Defeq.indDF (hB.auxParams_congr a · hps₁) (fun i => his₁ (i.cast aux.nindices_eq))
              have hindProp : E[Γ] ⊢ (E.get η).block.sortType η (.inr a) (fun j => ⟦rls j⟧) ps' is' : .prop := by
                rw [hlevEq] at hsortEq; exact hsortEq.right
              have hmajTy : E[Γ] ⊢ maj' : (E.get η).block.sortType η (.inr a) (fun j => ⟦rls j⟧) ps' is' :=
                (TypeEq.ofDefEq hsortEq).conv hmaj₁.right
              obtain ⟨hvauxPsSz, hstA, rauxPs, hrauxPs, hdefAuxPs⟩ :=
                eval_array_sound ih hst hΓ hauxden.paramsSize hauxden.params (EnvRep.of_array hls hdls hps hdps) hvp
              have hauxPsDef : ∀ q, E[Γ] ⊢ (E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps' q ≡ rauxPs q :
                  (E.get aux.head).block.paramType ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
                    ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps') q := fun q =>
                hdefAuxPs q _ (hauxPs q)
              have hnf0' : (aux.containerSig.ctors aux.sort c₀').nfields = 0 := harity_eq.1.trans hnf0
              have hnr0' : (aux.containerSig.ctors aux.sort c₀').nrecFields = 0 := harity_eq.2.trans hnr0
              let afds0 : Fin (aux.containerSig.ctors aux.sort c₀').nfields → Expr ζ ℓ n :=
                fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnf0') (Nat.not_lt_zero _)
              let arec0 : Fin (aux.containerSig.ctors aux.sort c₀').nrecFields → Expr ζ ℓ n :=
                fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnr0') (Nat.not_lt_zero _)
              have hρaux : EnvRep E Γ
                  (VEnv.mk ((kI.auxSorts[a.val]'ha_lt).levels.map (·.inst fls)) pA.1.toList.reverse)
                  (fun q => (rlsAux q).inst rls)
                  (Fin.append rauxPs afds0) := by
                refine .mk (by simp [hauxden.levelsSize])
                  (envRep_inst_levels hauxden.levelsSize hrlsAux hls hdls)
                  (by rw [List.length_reverse, Array.length_toList, hvauxPsSz, hnf0', Nat.add_zero])
                  fun idx hidx => ?_
                rw [List.getElem_reverse]
                have hidx' : idx < aux.containerSig.nparams := by rw [hnf0', Nat.add_zero] at hidx; exact hidx
                have hv : (⟨aux.containerSig.nparams + (aux.containerSig.ctors aux.sort c₀').nfields - 1 - idx, by omega⟩ :
                    Var (aux.containerSig.nparams + (aux.containerSig.ctors aux.sort c₀').nfields)) =
                    Fin.castAdd _ ⟨aux.containerSig.nparams - 1 - idx, by omega⟩ := Fin.ext (by simp [hnf0'])
                rw [hv, Fin.append_left]
                simpa [hvauxPsSz, hnf0'] using
                  hrauxPs ⟨aux.containerSig.nparams - 1 - idx, by dsimp only [aux] at hidx' ⊢; omega⟩
              obtain ⟨hctorIsSz, hstB, rctorIs, hrctorIs, hdefCtorIs⟩ :=
                eval_array_sound ih hstA hΓ hkcAden.targetSize hkcAden.targetIndices hρaux hci
              have hctorTy0 : E[Γ] ⊢ (E.get η).block.auxCtorTerm η (fun j => ⟦rls j⟧) ps' a c₀
                  (fun f => absurd f.isLt (by omega)) (fun f => absurd f.isLt (by omega)) :
                  .ind aux.head aux.sort ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
                    ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps')
                    (fun i => ((((E.get aux.head).block.ctors aux.sort c₀').targetIndices i).instL
                      ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))).subst
                      (Fin.append ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps') afds0)) := by
                unfold Inductive.auxCtorTerm
                exact Defeq.ctorDF
                  (fds₁ := afds0) (fds₂ := afds0) (recFds₁ := arec0) (recFds₂ := arec0)
                  (fieldLevels := fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnf0') (Nat.not_lt_zero _))
                  (recFieldLevels := fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnr0') (Nat.not_lt_zero _))
                  hauxPs (fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnf0') (Nat.not_lt_zero _))
                  (fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnr0') (Nat.not_lt_zero _))
                  (fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnf0') (Nat.not_lt_zero _))
                  (fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnr0') (Nat.not_lt_zero _))
                  (Defeq.indDF hauxPs fun i =>
                    (hB_a.targetIndex_congr aux.sort c₀' i hauxPs (fds₁ := afds0) (fds₂ := afds0)
                      (fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnf0') (Nat.not_lt_zero _))).left)
              obtain ⟨_, _, hconvIdx⟩ := all2ArrStore_eq_true hstB
                (fun _ _ _ _ _ h1 h2 => ih.conv_inv h1 h2) hconvB
              have hisEq : ∀ i : Fin (aux.containerSig.nindices aux.sort),
                  E[Γ] ⊢ is' (i.cast aux.nindices_eq) ≡
                    ((((E.get aux.head).block.ctors aux.sort c₀').targetIndices i).instL
                      ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))).subst
                      (Fin.append ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps') afds0) :
                    (E.get aux.head).block.indexType ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
                      aux.sort ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps')
                      (fun k => is' (k.cast aux.nindices_eq)) i := by
                intro i
                have hti_congr := hB_a.targetIndex_congr aux.sort c₀' i hauxPsDef (fds₁ := afds0) (fds₂ := afds0)
                  (fun f => absurd (Nat.lt_of_lt_of_eq f.isLt hnf0') (Nat.not_lt_zero _))
                have h1 := hdefCtorIs i _ (by rw [← hauxLs_eq]; exact hti_congr.right)
                rw [← hauxLs_eq] at h1
                obtain ⟨sc1, _, hsc1, _, hci'⟩ := hconvIdx i.val (by omega) (by omega)
                have hc := ih.conv hsc1 hΓ (hdis (i.cast aux.nindices_eq)) (hrctorIs i)
                  (hauxIs i) h1.right hci'
                exact hc.trans (Defeq.retype hE hΓ (hti_congr.trans h1).symm hc.right)
              have hctorTy : E[Γ] ⊢ (E.get η).block.auxCtorTerm η (fun j => ⟦rls j⟧) ps' a c₀
                  (fun f => absurd f.isLt (by omega)) (fun f => absurd f.isLt (by omega)) :
                  (E.get η).block.sortType η (.inr a) (fun j => ⟦rls j⟧) ps' is' := by
                rw [Inductive.sortType_inr]
                exact (TypeEq.ofDefEq (Defeq.indDF hauxPs hisEq)).symm.conv hctorTy0
              have hklike : ∀ {T}, E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
                  E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡ mins' (.inr a) c₀ : T := by
                intro T hT
                have hkl' := WHRed.klike_aux_defeq hE hΓ hindProp hmajTy hctorTy hT
                have hiota0 : (E.get η).block.auxIotaRhs η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' a c₀
                    (fun f => absurd f.isLt (by omega)) (fun f => absurd f.isLt (by omega)) = mins' (.inr a) c₀ := by
                  unfold Inductive.auxIotaRhs
                  rw [expr_apps_zero_eq hnih0, expr_apps_zero_eq hnr0, expr_apps_zero_eq hnf0]
                rwa [hiota0] at hkl'
              have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
                  E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r' : T := fun T hT =>
                have h1 := applySpine_head_defeq hE hΓ (fun h => hklike h) hT
                h1.trans (hdefr' T h1.right)
              obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₂ hΓ hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw'
              exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
    | none =>
      -- Auxiliary K-like did not fire: WHNF major premise
      obtain ⟨majV, s₂, hmajW, hw⟩ := storeM_bind_eq_some hw
      have hst2 := ih.whnf_inv hst1 hmajW
      have hmajTy0 : ∃ Tm, E[Γ] ⊢ maj' : Tm := by
        have ⟨_, _, _, _, _, _, _, _, _, _, hm, _, _⟩ := Defeq.recr_inv hrecTy
        exact ⟨_, hm.right⟩
      obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.whnf hst1 hΓ hdmaj hmajTy0 hmajW
      have hrecMaj : ∀ {T}, E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
          E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡
            .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' rmaj : T := fun hT =>
        (Frame.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is').plug_defeq hE hΓ
          (fun hm => hdefmaj _ hm) hT
      split at hw
      · -- Auxiliary ι reduction on container constructor
        rename_i cPos cSort c' fls₂ vps₂ vfds vrec
        by_cases hmatch : (cPos == (kI.auxSorts[a.val]'ha_lt).containerPos && cSort == (kI.auxSorts[a.val]'ha_lt).sort) = true; swap
        · simp only [Bool.not_eq_true] at hmatch; simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hw; obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
        simp only [hmatch, ↓reduceIte] at hw
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        obtain ⟨hpeq, hseq⟩ := hmatch
        subst cPos; subst cSort
        cases hrmaj with | @neutral _ _ _ spM hhd hlen_m _ =>
        cases spM with | cons _ _ => simp at hlen_m | nil =>
        cases hhd with | @ctor _ _ _ _ _ _ _ _ _ rlsC psC hs' hc' fdsC recC hlu' hls₂ hdls₂ hps₂ hdps₂ hfds₂ hdfds₂ hrec₂ hdrec₂ =>
        have hpair := Option.some.inj (hauxden.containerLookup.symm.trans hlu')
        cases hpair
        have hsortEq : (⟨(kI.auxSorts[a.val]'ha_lt).sort, hs'⟩ : Fin aux.containerSig.nsorts) = aux.sort :=
          Fin.ext hauxden.sortEq
        generalize (⟨(kI.auxSorts[a.val]'ha_lt).sort, hs'⟩ : Fin aux.containerSig.nsorts) = sA at hc' fdsC recC hfds₂ hdfds₂ hrec₂ hdrec₂ hdefmaj hsortEq
        subst hsortEq
        have hc_aux : c' < ι.auxNctors a := by
          rw [← aux.nctors_eq]; exact hc'
        let c₀ : Fin (ι.auxNctors a) := ⟨c', hc_aux⟩
        have hac_lt : c' < (kI.auxSorts[a.val]'ha_lt).ctors.size := by rw [hauxden.ctorsSize]; exact hc_aux
        have hmi_eq : kI.minorIdx (.inr a.val) c' = ι.minorIdx (.inr a) c₀ :=
          hden.minorIdx_eq (.inr a) c₀
        have hmi_lt : kI.minorIdx (.inr a.val) c' < vmins.size := by
          rw [hmi_eq, hmins]; exact ι.minorIdx_lt (.inr a) c₀
        simp only [Array.getElem?_eq_getElem hac_lt, Array.getElem?_eq_getElem hmi_lt] at hw
        by_cases hszCond : (vfds.size == ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ctorNfields &&
            vrec.size == ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ctorNrecFields) = true; swap
        · simp only [Bool.not_eq_true] at hszCond; simp only [hszCond, Bool.false_eq_true, ↓reduceIte] at hw; obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
        simp only [hszCond, ↓reduceIte] at hw
        have hacden := hauxden.ctors c₀
        have harity_eq := aux.ctorArity_eq c₀
        have hfds_sz : vfds.size = (ι.auxCtors a c₀).ctorNfields := by
          rw [hfds₂]; simpa [c₀] using harity_eq.1
        have hrec_sz : vrec.size = (ι.auxCtors a c₀).ctorNrecFields := by
          rw [hrec₂]; simpa [c₀] using harity_eq.2
        have hdfds_aux : ∀ f : Fin (ι.auxCtors a c₀).ctorNfields,
            Val.Rep E Γ (vfds[f.val]'(hfds_sz.symm ▸ f.isLt)) (fdsC (f.cast harity_eq.1.symm)) := by
          intro f; simpa using hdfds₂ (f.cast harity_eq.1.symm)
        have hdrec_aux : ∀ f : Fin (ι.auxCtors a c₀).ctorNrecFields,
            Val.Rep E Γ (vrec[f.val]'(hrec_sz.symm ▸ f.isLt)) (recC (f.cast harity_eq.2.symm)) := by
          intro f; simpa using hdrec₂ (f.cast harity_eq.2.symm)
        obtain ⟨ihs, s₃, hihs, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨r1, s₄, hr1, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨r2, s₅, hr2, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨r3, s₆, hr3, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨v', s₇, hfold, hw⟩ := storeM_bind_eq_some hw
        let fdsA : Fin (ι.auxCtors a c₀).ctorNfields → Expr ζ ℓ n :=
          fun f => fdsC (f.cast harity_eq.1.symm)
        let recA : Fin (ι.auxCtors a c₀).ctorNrecFields → Expr ζ ℓ n :=
          fun f => recC (f.cast harity_eq.2.symm)
        obtain ⟨hs₃, hihsSz, hihsGet⟩ := mapMStore_eq_some hst2 (fun idx _ sa sb hsa hstep => by
          obtain ⟨_, _, hstep⟩ := storeM_ofOption_bind_eq_some hstep
          obtain ⟨_, _, hstep⟩ := storeM_ofOption_bind_eq_some hstep
          obtain ⟨_, _, hstep⟩ := storeM_ofOption_bind_eq_some hstep
          obtain ⟨_, _, hstep⟩ := storeM_ofOption_bind_eq_some hstep
          split at hstep
          · obtain ⟨_, sc, h1, h2⟩ := storeM_bind_eq_some hstep
            obtain ⟨_, rfl⟩ := storeM_pure_eq_some h2
            exact (StorePres.mapMStore fun _ => ih.eval_pres _ _).pres _ _ _ hsa h1
          · exact ih.eval_inv hsa hstep) hihs
        have hihsSz' : ihs.size = (ι.auxCtors a c₀).nIhs := by
          rw [hihsSz, Array.size_ofFn]; exact hacden.ihFieldPosSize
        have hallIhs : ∀ r : Fin (ι.auxCtors a c₀).nIhs,
            ∃ ri : Expr ζ ℓ n,
              Val.Rep E Γ (ihs[r.val]'(hihsSz'.symm ▸ r.isLt)) ri ∧
              ∀ T, E[Γ] ⊢ (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' fdsA recA r : T →
                E[Γ] ⊢ (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' fdsA recA r ≡ ri : T := by
          intro r
          have hr_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihFieldPos.size := by
            rw [hacden.ihFieldPosSize]; exact r.isLt
          have htg_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTarget.size := by
            rw [hacden.ihTargetSize]; exact r.isLt
          have ht_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTele.size := by
            rw [hacden.ihTeleSize]; exact r.isLt
          have hi_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihIndices.size := by
            rw [hacden.ihIndicesSize]; exact r.isLt
          obtain ⟨sa, sb, hsa, _, hstep_r⟩ := hihsGet r.val (by simpa using hr_lt) (hihsSz'.symm ▸ r.isLt)
          simp only [Array.getElem_ofFn, Fin.getElem_fin] at hstep_r
          obtain ⟨target, htg, hstep_r⟩ := storeM_ofOption_bind_eq_some hstep_r
          obtain ⟨tele, htl, hstep_r⟩ := storeM_ofOption_bind_eq_some hstep_r
          obtain ⟨idxs, hid, hstep_r⟩ := storeM_ofOption_bind_eq_some hstep_r
          obtain ⟨vr, hvr_opt, hstep_r⟩ := storeM_ofOption_bind_eq_some hstep_r
          rw [Array.getElem?_eq_getElem htg_lt, Option.some.injEq] at htg; subst htg
          rw [Array.getElem?_eq_getElem ht_lt, Option.some.injEq] at htl; subst htl
          rw [Array.getElem?_eq_getElem hi_lt, Option.some.injEq] at hid; subst hid
          have hfpEq : ((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihFieldPos[r.val]'hr_lt =
              ((ι.auxCtors a c₀).ihFieldPos r).val := hacden.ihFieldPos r
          rw [hfpEq] at hvr_opt
          have hfpLt := ((ι.auxCtors a c₀).ihFieldPos r).isLt
          have hvr_rep : Val.Rep E Γ vr (Fin.append fdsA recA ((ι.auxCtors a c₀).ihFieldPos r)) := by
            by_cases hlt : ((ι.auxCtors a c₀).ihFieldPos r).val < vfds.size
            · simp only [hlt, ↓reduceIte, Array.getElem?_eq_getElem hlt, Option.some.injEq] at hvr_opt
              subst hvr_opt
              have hcast : (ι.auxCtors a c₀).ihFieldPos r =
                  Fin.castAdd _ ⟨((ι.auxCtors a c₀).ihFieldPos r).val, by omega⟩ := Fin.ext rfl
              conv_rhs => rw [hcast, Fin.append_left]
              exact hdfds_aux ⟨((ι.auxCtors a c₀).ihFieldPos r).val, by omega⟩
            · simp only [hlt, ↓reduceIte, Array.getElem?_eq_getElem (by omega : ((ι.auxCtors a c₀).ihFieldPos r).val - vfds.size < vrec.size),
                Option.some.injEq] at hvr_opt
              subst hvr_opt
              have hcast : (ι.auxCtors a c₀).ihFieldPos r =
                  Fin.natAdd _ ⟨((ι.auxCtors a c₀).ihFieldPos r).val - (ι.auxCtors a c₀).ctorNfields, by omega⟩ :=
                Fin.ext (by simp; omega)
              conv_rhs => rw [hcast, Fin.append_right]
              simpa [hfds_sz] using hdrec_aux ⟨((ι.auxCtors a c₀).ihFieldPos r).val - (ι.auxCtors a c₀).ctorNfields, by omega⟩
          have hfieldsSz : (vfds ++ vrec).size = (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields := by
            simp [hfds_sz, hrec_sz]
          have hfieldsRev : (vfds ++ vrec).toList.reverse = vrec.toList.reverse ++ vfds.toList.reverse := by
            simp
          have hfieldsRep : ∀ i : Fin ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields),
              Val.Rep E Γ ((vfds ++ vrec)[i.val]'(hfieldsSz.symm ▸ i.isLt)) (Fin.append fdsA recA i) := by
            intro i
            cases i using Fin.addCases with
            | left f =>
              rw [Array.getElem_append_left (by rw [hfds_sz]; exact f.isLt), Fin.append_left]
              exact hdfds_aux f
            | right rf =>
              rw [Array.getElem_append_right (by rw [hfds_sz]; exact Nat.le_add_right _ _), Fin.append_right]
              simpa [hfds_sz] using hdrec_aux rf
          split at hstep_r
          · -- arity = 0
            rename_i hempty
            simp only [Array.isEmpty_iff_size_eq_zero] at hempty
            have har0 : (ι.auxCtors a c₀).ihArity r = 0 := by
              have hsz := (hacden.ihTele r).size
              rw [hempty] at hsz; omega
            obtain ⟨ihIs, _, hmapIs, hpure⟩ := storeM_bind_eq_some hstep_r
            obtain ⟨hihEq, _⟩ := storeM_pure_eq_some hpure
            have hρall : EnvRep E Γ
                (VEnv.mk fls (vrec.toList.reverse ++ vfds.toList.reverse ++ vps.toList.reverse)) rls
                (Fin.append ps' (Fin.append fdsA recA)) := by
              rw [← hfieldsRev]
              exact EnvRep.of_reverse_append hls hdls hps hdps hfieldsSz hfieldsRep
            have hidxEqK : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields + (ι.auxCtors a c₀).ihArity r =
                ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields) := by omega
            have hidxDen : ∀ i : Fin (ι.allNindices ((ι.auxCtors a c₀).ihTarget r)),
                KExpr.Denotes E ι.nlevels (ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields))
                  ((((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihIndices[r.val]'hi_lt)[i.val]'(
                    (hacden.ihIndicesRow r).symm ▸ i.isLt))
                  (exprCast hidxEqK (((aux.ctors c₀).ihIndices r i).instSelf η)) := fun i =>
              (hacden.ihIndices r i).heqCast hidxEqK (exprCast_heq hidxEqK _).symm
            obtain ⟨hihIsSz, _, rihIs, hrihIs, hdefIhIs⟩ :=
              eval_array_sound ih hsa hΓ (hacden.ihIndicesRow r) hidxDen hρall hmapIs
            refine ⟨.recr η ((ι.auxCtors a c₀).ihTarget r)
                (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' rihIs (Fin.append fdsA recA ((ι.auxCtors a c₀).ihFieldPos r)),
              ?_, fun T hT => ?_⟩
            · rw [hihEq]
              exact .neutral (sp' := []) (.recr hlu (hacden.ihTarget r) hls hdls hdl hps hdps hms hdms
                hmins hdmins hihIsSz hrihIs hvr_rep) rfl (fun _ hi => absurd hi (by simp))
            · have hsub : Fin.append (Fin.append ps' fdsA) recA ≍ Fin.append ps' (Fin.append fdsA recA) :=
                Function.hfunext (congrArg Fin (Nat.add_assoc _ _ _)) fun v₁ v₂ hv => by
                  have hveq := fin_val_eq_of_heq (Nat.add_assoc _ _ _) hv
                  cases v₁ using Fin.addCases with
                  | left u =>
                    cases u using Fin.addCases with
                    | left p =>
                      have h2 : v₂ = Fin.castAdd _ p := Fin.ext (by simp only [Fin.val_castAdd] at hveq ⊢; exact hveq.symm)
                      subst h2; simp
                    | right f =>
                      have h2 : v₂ = Fin.natAdd _ (Fin.castAdd _ f) := Fin.ext (by simp only [Fin.val_castAdd, Fin.val_natAdd] at hveq ⊢; exact hveq.symm)
                      subst h2; simp
                  | right rf =>
                    have h2 : v₂ = Fin.natAdd _ (Fin.natAdd _ rf) := Fin.ext (by simp only [Fin.val_natAdd] at hveq ⊢; omega)
                    subst h2; simp
              have hih_eq := auxCtor_iotaIH_zero
                (η := η) (ls := fun j => ⟦rls j⟧) (l := ⟦rl⟧)
                (ps := ps') (ms := ms') (mins := mins')
                (aux.ctors c₀) r har0 hidxEqK hsub
              rw [hih_eq] at hT ⊢
              have hB := hE.inductiveWF η
              have ⟨ps₁, ms₁, mins₁, is₁, maj₁, hallowed, hps₁, hms₁, hmins₁, his₁, hmaj₁, hres₁, hT₁⟩ :=
                Defeq.recr_inv hT
              have his₂ := fun i => (his₁ i).trans (hdefIhIs i _ (his₁ i).right)
              have hres₂ := hB.motiveResult_congr _ hΓ hps₁ (hms₁ _) his₂ hmaj₁
              exact hT₁.symm.conv
                ((Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₁ hmaj₁ hres₁).symm.trans
                  (Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₂ hmaj₁ hres₂))
          · -- arity > 0: use `mkRecIHExpr_spec` + `EnvRep.of_ihEnv`!
            have hihEnv := EnvRep.of_ihEnv hls hdls hdl hms hdms hmins hdmins hvr_rep
              hps hdps hfieldsSz hfieldsRep
            rw [hfieldsRev] at hihEnv
            have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
            have haEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields =
                ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields) := by omega
            have hbEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields + (ι.auxCtors a c₀).ihArity r =
                ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields) + (ι.auxCtors a c₀).ihArity r := by omega
            have hteleCast : KTele.Denotes E ι.nlevels
                (ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields))
                (ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields) + (ι.auxCtors a c₀).ihArity r)
                (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTele[r.val]'ht_lt)
                (ctxCast haEq hbEq (((aux.ctors c₀).ihTele r).instSelf η)) :=
              (hacden.ihTele r).heqCast haEq hbEq (ctxCast_heq haEq hbEq _).symm
            have hidxCast : ∀ i : Fin (ι.allNindices ((ι.auxCtors a c₀).ihTarget r)),
                KExpr.Denotes E ι.nlevels
                  (ι.nparams + ((ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields) + (ι.auxCtors a c₀).ihArity r)
                  ((((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihIndices[r.val]'hi_lt)[i.val]'(
                    (hacden.ihIndicesRow r).symm ▸ i.isLt))
                  (exprCast hbEq (((aux.ctors c₀).ihIndices r i).instSelf η)) := fun i =>
              (hacden.ihIndices r i).heqCast hbEq (exprCast_heq hbEq _).symm
            obtain ⟨ihE', hihDen, hihEq⟩ := mkRecIHExpr_spec hlu
              hteleCast (hacden.ihIndicesRow r) hidxCast
              (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' (Fin.append fdsA recA)
              (Fin.append fdsA recA ((ι.auxCtors a c₀).ihFieldPos r))
            have hihDen' : KExpr.Denotes E (ι.nlevels + 1) _
                (mkRecIHExpr pos kI.nlevels kI.params.size vms.size vmins.size (vfds.size + vrec.size)
                  (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTarget[r.val]'htg_lt)
                  (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihTele[r.val]'ht_lt)
                  (((kI.auxSorts[a.val]'ha_lt).ctors[c']'hac_lt).ihIndices[r.val]'hi_lt)) ihE' := by
              simpa [c₀, hden.nlevelsEq, hnp, hms, hmins, hfds_sz, hrec_sz, hacden.ihTarget r] using hihDen
            obtain ⟨ri, hri, hdefri⟩ := ih.eval hsa hΓ hihDen' hihEnv hstep_r
            refine ⟨ri, hri, fun T hT => ?_⟩
            have hs1 : (fun j => (⟦snocFn rls rl j⟧ : Level ℓ)) =
                snocFn (fun j => ⟦rls j⟧) ⟦rl⟧ := by
              funext j; cases j using Fin.lastCases <;> simp [snocFn]
            rw [hs1, hihEq] at hdefri
            have hsub_eq : Ctx.lam
                  (Expr.recr η ((ι.auxCtors a c₀).ihTarget r) (fun j => ⟦rls j⟧) ⟦rl⟧
                    (fun i => (ps' i).wkN ((ι.auxCtors a c₀).ihArity r))
                    (fun t => (ms' t).wkN ((ι.auxCtors a c₀).ihArity r))
                    (fun t c => (mins' t c).wkN ((ι.auxCtors a c₀).ihArity r))
                    (fun i => Expr.subst (Subst.liftN (Fin.append ps' (Fin.append fdsA recA)) ((ι.auxCtors a c₀).ihArity r))
                      (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (exprCast hbEq (Expr.instSelf η ((aux.ctors c₀).ihIndices r i)))))
                    ((Fin.append fdsA recA ((ι.auxCtors a c₀).ihFieldPos r)).applyBound ((ι.auxCtors a c₀).ihArity r)))
                  (Ctx.substN (Fin.append ps' (Fin.append fdsA recA)) ((ι.auxCtors a c₀).ihArity r)
                    (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (ctxCast haEq hbEq (Ctx.instSelf η ((aux.ctors c₀).ihTele r))))) =
                (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' fdsA recA r := by
              unfold AuxCtor.iotaIH AuxCtor.instantiatedIhTele AuxCtor.instantiatedIhIndices
              have hsub : Fin.append ps' (Fin.append fdsA recA) ≍ Fin.append (Fin.append ps' fdsA) recA :=
                Function.hfunext (congrArg Fin (by omega)) fun v₁ v₂ hv => by
                  cases v₂ using Fin.addCases with
                  | left u =>
                    cases u using Fin.addCases with
                    | left p =>
                      have h1 : v₁ = Fin.castAdd _ p := Fin.ext (by
                        have := fin_val_eq_of_heq (by omega) hv; simp [this])
                      subst h1; simp
                    | right f =>
                      have h1 : v₁ = Fin.natAdd _ (Fin.castAdd _ f) := Fin.ext (by
                        have := fin_val_eq_of_heq (by omega) hv; simp [this])
                      subst h1; simp
                  | right rf =>
                    have h1 : v₁ = Fin.natAdd _ (Fin.natAdd _ rf) := Fin.ext (by
                      have := fin_val_eq_of_heq (by omega) hv; simp [this]; omega)
                    subst h1; simp
              have hsubLift : Subst.liftN (Fin.append ps' (Fin.append fdsA recA)) ((ι.auxCtors a c₀).ihArity r) ≍
                  Subst.liftN (Fin.append (Fin.append ps' fdsA) recA) ((ι.auxCtors a c₀).ihArity r) :=
                congr(Subst.liftN (m := $(by omega)) $hsub _)
              have h1 : Ctx.substN (Fin.append ps' (Fin.append fdsA recA)) ((ι.auxCtors a c₀).ihArity r)
                    ((ctxCast haEq hbEq (((aux.ctors c₀).ihTele r).instSelf η)){fun j => (⟦rls j⟧ : Level ℓ)}) =
                  Ctx.substN (Fin.append (Fin.append ps' fdsA) recA) ((ι.auxCtors a c₀).ihArity r)
                    ((((aux.ctors c₀).ihTele r).instSelf η){fun j => (⟦rls j⟧ : Level ℓ)}) :=
                eq_of_heq (congr(Ctx.substN (m := $(by omega)) $hsub _
                  $(ctxCast_instL_heq haEq hbEq (fun j => (⟦rls j⟧ : Level ℓ)) (((aux.ctors c₀).ihTele r).instSelf η))))
              have h2 : (fun i => Expr.subst
                    (Subst.liftN (Fin.append ps' (Fin.append fdsA recA)) ((ι.auxCtors a c₀).ihArity r))
                    (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (exprCast hbEq (((aux.ctors c₀).ihIndices r i).instSelf η)))) =
                  (fun i => Expr.subst
                    (Subst.liftN (Fin.append (Fin.append ps' fdsA) recA) ((ι.auxCtors a c₀).ihArity r))
                    (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (((aux.ctors c₀).ihIndices r i).instSelf η))) := by
                funext i
                exact eq_of_heq (congr(Expr.subst (m := $(by omega)) $hsubLift
                  $(exprCast_instL_heq hbEq (fun j => (⟦rls j⟧ : Level ℓ)) (((aux.ctors c₀).ihIndices r i).instSelf η))))
              rw [h1, h2]
            rw [← hsub_eq] at hT ⊢
            exact hdefri T hT
        choose rihs hrihs hdefihs using hallIhs
        have hminRep : Val.Rep E Γ (vmins[kI.minorIdx (.inr a.val) c']'hmi_lt)
            (mins' (.inr a) c₀) := by
          simpa [hmi_eq] using hdmins (.inr a) c₀
        obtain ⟨hs₄, e1, he1, hdef1⟩ := array_foldlM_apply_sound hE ih hs₃ hΓ hminRep hfds_sz hdfds_aux hr1
        obtain ⟨hs₅, e2, he2, hdef2⟩ := array_foldlM_apply_sound hE ih hs₄ hΓ he1 hrec_sz hdrec_aux hr2
        obtain ⟨hs₆, e3, he3, hdef3⟩ := array_foldlM_apply_sound hE ih hs₅ hΓ he2 hihsSz' hrihs hr3
        obtain ⟨hs₇, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hs₆ hΓ he3 hlen hsp hfold
        have hheadRed : ∀ {T}, E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
            E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡ e3 : T := by
          intro T hT
          have h1 := hrecMaj hT
          have hctor_eq : Expr.ctor aux.head aux.sort ⟨c', hc'⟩
              (fun j => ⟦rlsC j⟧) psC fdsC recC =
              Expr.ctor aux.head aux.sort (c₀.cast aux.nctors_eq.symm)
                (fun j => ⟦rlsC j⟧) psC (fun f => fdsA (f.cast harity_eq.1))
                (fun f => recA (f.cast harity_eq.2)) := by
            congr 1
          rw [hctor_eq] at h1
          have h2 := WHRed.auxIota_defeq (c := c₀) hE hΓ h1.right
          have h3 := apps_congr_defeq hE hΓ
            (fun h => apps_congr_defeq hE hΓ (fun h' => hdef1 _ h') (fun _ {_} h' => h') h)
            (fun i {_} h => hdefihs i _ h) h2.right
          have h4 := apps_congr_defeq hE hΓ (fun h => hdef2 _ h) (fun _ {_} h => h) h3.right
          exact h1.trans (h2.trans (h3.trans (h4.trans (hdef3 T h4.right))))
        have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
            E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r' : T := fun T hT =>
          have h1 := applySpine_head_defeq hE hΓ (fun h => hheadRed h) hT
          h1.trans (hdefr' T h1.right)
        obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₇ hΓ hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
        exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
      · -- Auxiliary structure η reduction (Corollary 2.10, `WHRed.structAuxIota_defeq`)
        by_cases hstCond : (kIa'.isStructure && (kI.auxSorts[a.val]'ha_lt).sort == 0 &&
            !kLevelEq ℓ (kIa'.level.inst ((kI.auxSorts[a.val]'ha_lt).levels.map (fun l : FLevel => l.inst fls))) .zero) = true; swap
        · simp only [Bool.not_eq_true] at hstCond; simp only [hstCond, Bool.false_eq_true, ↓reduceIte] at hw; obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
        simp only [hstCond, ↓reduceIte] at hw
        simp only [Bool.and_eq_true, beq_iff_eq] at hstCond
        obtain ⟨⟨hist, hsort0⟩, _⟩ := hstCond
        obtain ⟨hs0, hc0, hstS⟩ := KInductive.isStructure_sound hkIa_den hist
        have hauxSortEq : aux.sort = ⟨0, hs0⟩ := Fin.ext (by rw [← hauxden.sortEq, hsort0])
        have hc0_aux : 0 < ι.auxNctors a := by rw [← aux.nctors_eq, hauxSortEq]; exact hc0
        let c₀ : Fin (ι.auxNctors a) := ⟨0, hc0_aux⟩
        have hct0 : 0 < kIa'.ctors.size := by rw [hkIa_den.ctorsSize]; exact hs0
        have hc0' : 0 < (kIa'.ctors[0]'hct0).size := by rw [hkIa_den.ctorsRow ⟨0, hs0⟩]; exact hc0
        have hac0 : 0 < (kI.auxSorts[a.val]'ha_lt).ctors.size := by rw [hauxden.ctorsSize]; exact hc0_aux
        have hmi_eq : kI.minorIdx (.inr a.val) 0 = ι.minorIdx (.inr a) c₀ :=
          hden.minorIdx_eq (.inr a) c₀
        have hmi0 : kI.minorIdx (.inr a.val) 0 < vmins.size := by
          rw [hmi_eq, hmins]; exact ι.minorIdx_lt (.inr a) c₀
        simp only [Array.getElem?_eq_getElem hct0, Option.bind_some,
          Array.getElem?_eq_getElem hc0', Array.getElem?_eq_getElem hac0,
          Array.getElem?_eq_getElem hmi0] at hw
        by_cases hszCond : ((kIa'.ctors[0][0]).ordinary.size == ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ctorNfields &&
            ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ctorNrecFields == 0) = true; swap
        · simp only [Bool.not_eq_true] at hszCond; simp only [hszCond, Bool.false_eq_true, ↓reduceIte] at hw; obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
        simp only [hszCond, ↓reduceIte] at hw
        simp only [Bool.and_eq_true, beq_iff_eq] at hszCond
        have hkcAden := hkIa_den.ctors ⟨0, hs0⟩ ⟨0, hc0⟩
        have hacden := hauxden.ctors c₀
        have harity_eq := aux.ctorArity_eq c₀
        have hcsigEq : aux.containerSig.ctors ⟨0, hs0⟩ ⟨0, hc0⟩ =
            aux.containerSig.ctors aux.sort (c₀.cast aux.nctors_eq.symm) :=
          ctors_congr_sort hauxSortEq.symm rfl
        have hnfEq : (kIa'.ctors[0][0]).ordinary.size = (ι.auxCtors a c₀).ctorNfields := by
          rw [hkcAden.ordinarySize, hcsigEq]; exact harity_eq.1
        have hnr0 : (ι.auxCtors a c₀).ctorNrecFields = 0 := by
          rw [← harity_eq.2, ← hcsigEq]
          exact Fin.eq_zero_of_isEmpty hstS.no_recursive
        obtain ⟨vauxPs, s₃, hvp, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨ihs, s₄, hihs, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨r1, s₅, hr1, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨r2, s₆, hr2, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨v', s₇, hfold, hw⟩ := storeM_bind_eq_some hw
        choose rlsAux hrlsAux hrlAuxEq using hauxden.levels
        have hauxLs_eq : (E.get η).block.auxLevels a (fun j => ⟦rls j⟧) =
            fun q => (⟦(rlsAux q).inst rls⟧ : Level ℓ) := by
          funext q; unfold Inductive.auxLevels; rw [← hrlAuxEq q, ← Level.mk_inst]; rfl
        obtain ⟨hvauxPsSz, hs₃, rauxPs, hrauxPs, hdefAuxPs⟩ :=
          eval_array_sound ih hst2 hΓ hauxden.paramsSize hauxden.params (EnvRep.of_array hls hdls hps hdps) hvp
        let projs := Array.ofFn fun f : Fin (kIa'.ctors[0][0]).ordinary.size =>
          Val.neutral (.structProj (kI.auxSorts[a.val]'ha_lt).containerPos 0 f.val
            ((kI.auxSorts[a.val]'ha_lt).levels.map (fun l : FLevel => l.inst fls)) vauxPs majV) []
        let projExprs : Fin (ι.auxCtors a c₀).ctorNfields → Expr ζ ℓ n := fun f =>
          hstS.projTerm aux.head (fun q => ⟦(rlsAux q).inst rls⟧) rauxPs
            (f.cast (by rw [← hnfEq, hkcAden.ordinarySize])) rmaj
        have hprojsSz : projs.size = (ι.auxCtors a c₀).ctorNfields := by simp [projs, hnfEq]
        have hprojsRep : ∀ f : Fin (ι.auxCtors a c₀).ctorNfields,
            Val.Rep E Γ (projs[f.val]'(hprojsSz.symm ▸ f.isLt)) (projExprs f) := by
          intro f
          simp only [projs, projExprs, Array.getElem_ofFn]
          exact .neutral (sp' := []) (.structProj hs0 hstS (by rw [← hkcAden.ordinarySize, hnfEq]; exact f.isLt)
            hauxden.containerLookup (by simp [hauxden.levelsSize])
            (envRep_inst_levels hauxden.levelsSize hrlsAux hls hdls)
            hvauxPsSz hrauxPs hrmaj) rfl (fun _ hi => absurd hi (by simp))
        have hB := hE.inductiveWF η
        have hB_a := hB.auxInductiveWF a
        have hst_a : (E.get aux.head).block.IsStructure aux.sort (c₀.cast aux.nctors_eq.symm) :=
          isStructure_congr_sort hauxSortEq.symm rfl hstS
        let trueProjs : Fin (ι.auxCtors a c₀).ctorNfields → Expr ζ ℓ n := fun f =>
          hst_a.projTerm aux.head ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
            ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps')
            (f.cast harity_eq.1.symm) rmaj
        have hprojCongr : ∀ (f : Fin (ι.auxCtors a c₀).ctorNfields) {T},
            E[Γ] ⊢ trueProjs f : T → E[Γ] ⊢ trueProjs f ≡ projExprs f : T := by
          intro f T hT
          have ⟨ps₁, _, _, _, _, _, hps₁, _, _, _, _, _, _⟩ := Defeq.recr_inv hrecTy
          have hpsu p := hB.paramType_conv p hps₁
          have hauxPs q := hB.auxParams_typed a q hpsu
          have hpsDef q := hdefAuxPs q _ (hauxPs q)
          have hpeq : projExprs f =
              hst_a.projTerm aux.head ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
                rauxPs (f.cast harity_eq.1.symm) rmaj := by
            dsimp only [projExprs, hst_a]
            rw [hauxLs_eq]
            exact projTerm_congr_sort hauxSortEq.symm rfl hstS rfl rmaj
          rw [hpeq]
          have h1 := hst_a.projTerm_congr hB_a (f.cast harity_eq.1.symm) hpsDef
            (by
              dsimp only [trueProjs] at hT
              rw [hst_a.projTerm_eq_recr] at hT
              have ⟨ps₂, _, _, is₁, _, _, hps₂, _, _, _, hmaj', _, _⟩ := Defeq.recr_inv hT
              have his₁ : is₁ = hst_a.indices := funext hst_a.no_indices.elim
              rw [Inductive.sortType_inl, his₁] at hmaj'
              exact (TypeEq.ofDefEq (Defeq.indDF hps₂ (fun i => hst_a.no_indices.elim i))).conv hmaj'.right)
          exact Defeq.retype hE hΓ h1 hT
        let rec0 : Fin (ι.auxCtors a c₀).ctorNrecFields → Expr ζ ℓ n :=
          fun f => absurd f.isLt (by omega)
        obtain ⟨hs₄, hihsSz, hihsGet⟩ := mapMStore_eq_some hs₃ (fun idx _ sa sb hsa hstep => by
          obtain ⟨_, _, hstep⟩ := storeM_ofOption_bind_eq_some hstep
          obtain ⟨_, _, hstep⟩ := storeM_ofOption_bind_eq_some hstep
          obtain ⟨_, _, hstep⟩ := storeM_ofOption_bind_eq_some hstep
          obtain ⟨_, _, hstep⟩ := storeM_ofOption_bind_eq_some hstep
          split at hstep
          · obtain ⟨_, sc, h1, h2⟩ := storeM_bind_eq_some hstep
            obtain ⟨_, rfl⟩ := storeM_pure_eq_some h2
            exact (StorePres.mapMStore fun _ => ih.eval_pres _ _).pres _ _ _ hsa h1
          · exact ih.eval_inv hsa hstep) hihs
        have hihsSz' : ihs.size = (ι.auxCtors a c₀).nIhs := by
          rw [hihsSz, Array.size_ofFn]; exact hacden.ihFieldPosSize
        have hallIhs : ∀ r : Fin (ι.auxCtors a c₀).nIhs,
            ∃ ri : Expr ζ ℓ n,
              Val.Rep E Γ (ihs[r.val]'(hihsSz'.symm ▸ r.isLt)) ri ∧
              ∀ T, E[Γ] ⊢ (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' projExprs rec0 r : T →
                E[Γ] ⊢ (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' projExprs rec0 r ≡ ri : T := by
          intro r
          have hr_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihFieldPos.size := by
            rw [hacden.ihFieldPosSize]; exact r.isLt
          have htg_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTarget.size := by
            rw [hacden.ihTargetSize]; exact r.isLt
          have ht_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTele.size := by
            rw [hacden.ihTeleSize]; exact r.isLt
          have hi_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices.size := by
            rw [hacden.ihIndicesSize]; exact r.isLt
          obtain ⟨sa, _, hsa, _, hstep_r⟩ := hihsGet r.val (by simpa using hr_lt) (hihsSz'.symm ▸ r.isLt)
          simp only [Array.getElem_ofFn, Fin.getElem_fin] at hstep_r
          obtain ⟨target, htg, hstep_r⟩ := storeM_ofOption_bind_eq_some hstep_r
          obtain ⟨tele, htl, hstep_r⟩ := storeM_ofOption_bind_eq_some hstep_r
          obtain ⟨idxs, hid, hstep_r⟩ := storeM_ofOption_bind_eq_some hstep_r
          obtain ⟨vr, hvr_opt, hstep_r⟩ := storeM_ofOption_bind_eq_some hstep_r
          rw [Array.getElem?_eq_getElem htg_lt, Option.some.injEq] at htg; subst htg
          rw [Array.getElem?_eq_getElem ht_lt, Option.some.injEq] at htl; subst htl
          rw [Array.getElem?_eq_getElem hi_lt, Option.some.injEq] at hid; subst hid
          have hfpEq : ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihFieldPos[r.val]'hr_lt =
              ((ι.auxCtors a c₀).ihFieldPos r).val := hacden.ihFieldPos r
          have hfpLt : ((ι.auxCtors a c₀).ihFieldPos r).val < projs.size := by
            have := ((ι.auxCtors a c₀).ihFieldPos r).isLt; omega
          rw [hfpEq, Array.getElem?_eq_getElem hfpLt, Option.some.injEq] at hvr_opt
          subst hvr_opt
          have hfpRep : Val.Rep E Γ (projs[((ι.auxCtors a c₀).ihFieldPos r).val]'hfpLt)
              (Fin.append projExprs rec0 ((ι.auxCtors a c₀).ihFieldPos r)) := by
            have hcast : (ι.auxCtors a c₀).ihFieldPos r =
                Fin.castAdd _ ⟨((ι.auxCtors a c₀).ihFieldPos r).val, by omega⟩ := Fin.ext rfl
            conv_rhs => rw [hcast, Fin.append_left]
            exact hprojsRep ⟨((ι.auxCtors a c₀).ihFieldPos r).val, by omega⟩
          split at hstep_r
          · rename_i hempty
            simp only [Array.isEmpty_iff_size_eq_zero] at hempty
            have har0 : (ι.auxCtors a c₀).ihArity r = 0 := by
              have hsz := (hacden.ihTele r).size
              rw [hempty] at hsz; omega
            obtain ⟨ihIs, _, hmapIs, hpure⟩ := storeM_bind_eq_some hstep_r
            obtain ⟨hihEq, _⟩ := storeM_pure_eq_some hpure
            have hρall := EnvRep.of_reverse_append hls hdls hps hdps hprojsSz hprojsRep
            have hidxEqK : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields + (ι.auxCtors a c₀).ihArity r =
                ι.nparams + (ι.auxCtors a c₀).ctorNfields := by omega
            have hidxDen : ∀ i : Fin (ι.allNindices ((ι.auxCtors a c₀).ihTarget r)),
                KExpr.Denotes E ι.nlevels (ι.nparams + (ι.auxCtors a c₀).ctorNfields)
                  ((((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices[r.val]'hi_lt)[i.val]'(
                    (hacden.ihIndicesRow r).symm ▸ i.isLt))
                  (exprCast hidxEqK (((aux.ctors c₀).ihIndices r i).instSelf η)) := fun i =>
              (hacden.ihIndices r i).heqCast hidxEqK (exprCast_heq hidxEqK _).symm
            obtain ⟨hihIsSz, _, rihIs, hrihIs, hdefIhIs⟩ :=
              eval_array_sound ih hsa hΓ (hacden.ihIndicesRow r) hidxDen hρall hmapIs
            refine ⟨.recr η ((ι.auxCtors a c₀).ihTarget r)
                (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' rihIs (Fin.append projExprs rec0 ((ι.auxCtors a c₀).ihFieldPos r)),
              ?_, fun T hT => ?_⟩
            · rw [hihEq]
              exact .neutral (sp' := []) (.recr hlu (hacden.ihTarget r) hls hdls hdl hps hdps hms hdms
                hmins hdmins hihIsSz hrihIs hfpRep) rfl (fun _ hi => absurd hi (by simp))
            · have hsub : Fin.append (Fin.append ps' projExprs) rec0 ≍ Fin.append ps' projExprs :=
                Function.hfunext (by rw [hnr0, Nat.add_zero]) fun v₁ v₂ hv => by
                  cases v₁ using Fin.addCases with
                  | left u =>
                    have hveq := fin_val_eq_of_heq (by rw [hnr0, Nat.add_zero]) hv
                    have h2 : v₂ = u := Fin.ext (by simp only [Fin.val_castAdd] at hveq; exact hveq.symm)
                    subst h2; simp
                  | right rf => exact absurd rf.isLt (by omega)
              have hih_eq := auxCtor_iotaIH_zero
                (η := η) (ls := fun j => ⟦rls j⟧) (l := ⟦rl⟧)
                (ps := ps') (ms := ms') (mins := mins')
                (aux.ctors c₀) r har0 hidxEqK hsub
              rw [hih_eq] at hT ⊢
              have ⟨ps₁, ms₁, mins₁, is₁, maj₁, hallowed, hps₁, hms₁, hmins₁, his₁, hmaj₁, hres₁, hT₁⟩ :=
                Defeq.recr_inv hT
              have his₂ := fun i => (his₁ i).trans (hdefIhIs i _ (his₁ i).right)
              have hres₂ := hB.motiveResult_congr _ hΓ hps₁ (hms₁ _) his₂ hmaj₁
              exact hT₁.symm.conv
                ((Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₁ hmaj₁ hres₁).symm.trans
                  (Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₂ hmaj₁ hres₂))
          · have hihEnv := EnvRep.of_ihEnv hls hdls hdl hms hdms hmins hdmins hfpRep
              hps hdps hprojsSz hprojsRep
            have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
            have haEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields =
                ι.nparams + (ι.auxCtors a c₀).ctorNfields := by omega
            have hbEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields + (ι.auxCtors a c₀).ihArity r =
                ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ihArity r := by omega
            have hteleCast : KTele.Denotes E ι.nlevels
                (ι.nparams + (ι.auxCtors a c₀).ctorNfields)
                (ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ihArity r)
                (((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTele[r.val]'ht_lt)
                (ctxCast haEq hbEq (((aux.ctors c₀).ihTele r).instSelf η)) :=
              (hacden.ihTele r).heqCast haEq hbEq (ctxCast_heq haEq hbEq _).symm
            have hidxCast : ∀ i : Fin (ι.allNindices ((ι.auxCtors a c₀).ihTarget r)),
                KExpr.Denotes E ι.nlevels
                  (ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ihArity r)
                  ((((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices[r.val]'hi_lt)[i.val]'(
                    (hacden.ihIndicesRow r).symm ▸ i.isLt))
                  (exprCast hbEq (((aux.ctors c₀).ihIndices r i).instSelf η)) := fun i =>
              (hacden.ihIndices r i).heqCast hbEq (exprCast_heq hbEq _).symm
            obtain ⟨ihE', hihDen, hihEq⟩ := mkRecIHExpr_spec hlu
              hteleCast (hacden.ihIndicesRow r) hidxCast
              (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' projExprs
              (Fin.append projExprs rec0 ((ι.auxCtors a c₀).ihFieldPos r))
            have hihDen' : KExpr.Denotes E (ι.nlevels + 1) _
                (mkRecIHExpr pos kI.nlevels kI.params.size vms.size vmins.size projs.size
                  (((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTarget[r.val]'htg_lt)
                  (((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTele[r.val]'ht_lt)
                  (((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices[r.val]'hi_lt)) ihE' := by
              rw [hden.nlevelsEq, hnp, hms, hmins, hprojsSz, hacden.ihTarget r]; exact hihDen
            obtain ⟨ri, hri, hdefri⟩ := ih.eval hsa hΓ hihDen' hihEnv hstep_r
            refine ⟨ri, hri, fun T hT => ?_⟩
            have hs1 : (fun j => (⟦snocFn rls rl j⟧ : Level ℓ)) =
                snocFn (fun j => ⟦rls j⟧) ⟦rl⟧ := by
              funext j; cases j using Fin.lastCases <;> simp [snocFn]
            rw [hs1, hihEq] at hdefri
            have hsub_eq : Ctx.lam
                  (Expr.recr η ((ι.auxCtors a c₀).ihTarget r) (fun j => ⟦rls j⟧) ⟦rl⟧
                    (fun i => (ps' i).wkN ((ι.auxCtors a c₀).ihArity r))
                    (fun t => (ms' t).wkN ((ι.auxCtors a c₀).ihArity r))
                    (fun t c => (mins' t c).wkN ((ι.auxCtors a c₀).ihArity r))
                    (fun i => Expr.subst (Subst.liftN (Fin.append ps' projExprs) ((ι.auxCtors a c₀).ihArity r))
                      (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (exprCast hbEq (Expr.instSelf η ((aux.ctors c₀).ihIndices r i)))))
                    ((Fin.append projExprs rec0 ((ι.auxCtors a c₀).ihFieldPos r)).applyBound ((ι.auxCtors a c₀).ihArity r)))
                  (Ctx.substN (Fin.append ps' projExprs) ((ι.auxCtors a c₀).ihArity r)
                    (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (ctxCast haEq hbEq (Ctx.instSelf η ((aux.ctors c₀).ihTele r))))) =
                (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' projExprs rec0 r := by
              unfold AuxCtor.iotaIH AuxCtor.instantiatedIhTele AuxCtor.instantiatedIhIndices
              have hsub : Fin.append ps' projExprs ≍ Fin.append (Fin.append ps' projExprs) rec0 :=
                Function.hfunext (by rw [hnr0, Nat.add_zero]) fun v₁ v₂ hv => by
                  cases v₂ using Fin.addCases with
                  | left u =>
                    have h1 : v₁ = u := Fin.ext (by have := fin_val_eq_of_heq (by rw [hnr0, Nat.add_zero]) hv; simp [this])
                    subst h1; simp
                  | right rf => exact absurd rf.isLt (by omega)
              have hsubLift : Subst.liftN (Fin.append ps' projExprs) ((ι.auxCtors a c₀).ihArity r) ≍
                  Subst.liftN (Fin.append (Fin.append ps' projExprs) rec0) ((ι.auxCtors a c₀).ihArity r) :=
                congr(Subst.liftN (m := $(by omega)) $hsub _)
              have h1 : Ctx.substN (Fin.append ps' projExprs) ((ι.auxCtors a c₀).ihArity r)
                    ((ctxCast haEq hbEq (((aux.ctors c₀).ihTele r).instSelf η)){fun j => (⟦rls j⟧ : Level ℓ)}) =
                  Ctx.substN (Fin.append (Fin.append ps' projExprs) rec0) ((ι.auxCtors a c₀).ihArity r)
                    ((((aux.ctors c₀).ihTele r).instSelf η){fun j => (⟦rls j⟧ : Level ℓ)}) :=
                eq_of_heq (congr(Ctx.substN (m := $(by omega)) $hsub _
                  $(ctxCast_instL_heq haEq hbEq (fun j => (⟦rls j⟧ : Level ℓ)) (((aux.ctors c₀).ihTele r).instSelf η))))
              have h2 : (fun i => Expr.subst
                    (Subst.liftN (Fin.append ps' projExprs) ((ι.auxCtors a c₀).ihArity r))
                    (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (exprCast hbEq (((aux.ctors c₀).ihIndices r i).instSelf η)))) =
                  (fun i => Expr.subst
                    (Subst.liftN (Fin.append (Fin.append ps' projExprs) rec0) ((ι.auxCtors a c₀).ihArity r))
                    (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (((aux.ctors c₀).ihIndices r i).instSelf η))) := by
                funext i
                exact eq_of_heq (congr(Expr.subst (m := $(by omega)) $hsubLift
                  $(exprCast_instL_heq hbEq (fun j => (⟦rls j⟧ : Level ℓ)) (((aux.ctors c₀).ihIndices r i).instSelf η))))
              rw [h1, h2]
            rw [← hsub_eq] at hT ⊢
            exact hdefri T hT
        choose rihs hrihs hdefihs using hallIhs
        have hihCongr : ∀ (r : Fin (ι.auxCtors a c₀).nIhs) {T},
            E[Γ] ⊢ (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' trueProjs rec0 r : T →
            E[Γ] ⊢ (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' trueProjs rec0 r ≡
              (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' projExprs rec0 r : T := by
          intro r T hT
          have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
          have ht_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTele.size := by
            rw [hacden.ihTeleSize]; exact r.isLt
          have hi_lt : r.val < ((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices.size := by
            rw [hacden.ihIndicesSize]; exact r.isLt
          have ⟨ps₁, _, _, _, _, _, hps₁, _, _, _, _, _, _⟩ := Defeq.recr_inv hrecTy
          have hpsu p := hB.paramType_conv p hps₁
          have hauxPs q := hB.auxParams_typed a q hpsu
          have hpsDef q := hdefAuxPs q _ (hauxPs q)
          have hmaj_ty : E[Γ] ⊢ rmaj : .ind aux.head aux.sort
              ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
              ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps') hst_a.indices := by
            have h1 := hrecMaj hrecTy
            have ⟨ps₂, _, _, is₂, _, _, hps₂, _, _, _, hmaj₂, _, _⟩ := Defeq.recr_inv h1.right
            have his₂ : (fun i => is₂ (i.cast aux.nindices_eq)) = hst_a.indices :=
              funext hst_a.no_indices.elim
            have h2 : E[Γ] ⊢ (E.get η).block.sortType η (.inr a) (fun j => ⟦rls j⟧) ps₂ is₂ ≡
                .ind aux.head aux.sort ((E.get η).block.auxLevels a (fun j => ⟦rls j⟧))
                  ((E.get η).block.auxParams η a (fun j => ⟦rls j⟧) ps') hst_a.indices typ := by
              rw [Inductive.sortType_inr, his₂]
              exact .ofDefEq (Defeq.indDF (hB.auxParams_congr a · hps₂) (fun i => hst_a.no_indices.elim i))
            exact h2.conv hmaj₂.right
          have htf : ∀ f : Fin (ι.auxCtors a c₀).ctorNfields,
              ∃ Tf, E[Γ] ⊢ trueProjs f ≡ projExprs f : Tf := fun f =>
            let ht := hst_a.projTerm_hasType hB_a (f.cast harity_eq.1.symm) hΓ hauxPs hmaj_ty
            ⟨_, hprojCongr f ht⟩
          have haEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields =
              ι.nparams + (ι.auxCtors a c₀).ctorNfields := by omega
          have hbEq : ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ctorNrecFields + (ι.auxCtors a c₀).ihArity r =
              ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ihArity r := by omega
          have hteleCast : KTele.Denotes E ι.nlevels
              (ι.nparams + (ι.auxCtors a c₀).ctorNfields)
              (ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ihArity r)
              (((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihTele[r.val]'ht_lt)
              (ctxCast haEq hbEq (((aux.ctors c₀).ihTele r).instSelf η)) :=
            (hacden.ihTele r).heqCast haEq hbEq (ctxCast_heq haEq hbEq _).symm
          have hidxCast : ∀ i : Fin (ι.allNindices ((ι.auxCtors a c₀).ihTarget r)),
              KExpr.Denotes E ι.nlevels
                (ι.nparams + (ι.auxCtors a c₀).ctorNfields + (ι.auxCtors a c₀).ihArity r)
                ((((kI.auxSorts[a.val]'ha_lt).ctors[0]'hac0).ihIndices[r.val]'hi_lt)[i.val]'(
                  (hacden.ihIndicesRow r).symm ▸ i.isLt))
                (exprCast hbEq (((aux.ctors c₀).ihIndices r i).instSelf η)) := fun i =>
            (hacden.ihIndices r i).heqCast hbEq (exprCast_heq hbEq _).symm
          obtain ⟨ihE₁, hihDen₁, hihEqAll⟩ := mkRecIHExpr_spec_forall hlu
            hteleCast (hacden.ihIndicesRow r) hidxCast
            (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins'
          have hihEq₁ := hihEqAll trueProjs (Fin.append trueProjs rec0 ((ι.auxCtors a c₀).ihFieldPos r))
          have hihEq₂ := hihEqAll projExprs (Fin.append projExprs rec0 ((ι.auxCtors a c₀).ihFieldPos r))
          have hrewrite : ∀ (fds : Fin (ι.auxCtors a c₀).ctorNfields → Expr ζ ℓ n),
              (Ctx.lam
                (.recr η ((ι.auxCtors a c₀).ihTarget r) (fun j => ⟦rls j⟧) ⟦rl⟧
                  (fun p => (ps' p).wkN ((ι.auxCtors a c₀).ihArity r))
                  (fun t => (ms' t).wkN ((ι.auxCtors a c₀).ihArity r))
                  (fun t c => (mins' t c).wkN ((ι.auxCtors a c₀).ihArity r))
                  (fun i => Expr.subst
                    (Subst.liftN (Fin.append ps' fds) ((ι.auxCtors a c₀).ihArity r))
                    (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (exprCast hbEq (((aux.ctors c₀).ihIndices r i).instSelf η))))
                  ((Fin.append fds rec0 ((ι.auxCtors a c₀).ihFieldPos r)).applyBound ((ι.auxCtors a c₀).ihArity r)))
                (Ctx.substN (Fin.append ps' fds) ((ι.auxCtors a c₀).ihArity r)
                  ((ctxCast haEq hbEq (((aux.ctors c₀).ihTele r).instSelf η)){fun j => (⟦rls j⟧ : Level ℓ)}))) =
              (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' fds rec0 r := by
            intro fds
            unfold AuxCtor.iotaIH AuxCtor.instantiatedIhTele AuxCtor.instantiatedIhIndices
            have hsub : Fin.append ps' fds ≍ Fin.append (Fin.append ps' fds) rec0 :=
              Function.hfunext (by rw [hnr0, Nat.add_zero]) fun v₁ v₂ hv => by
                cases v₂ using Fin.addCases with
                | left u =>
                  have h1 : v₁ = u := Fin.ext (by have := fin_val_eq_of_heq (by rw [hnr0, Nat.add_zero]) hv; simp [this])
                  subst h1; simp
                | right rf => exact absurd rf.isLt (by omega)
            have hsubLift : Subst.liftN (Fin.append ps' fds) ((ι.auxCtors a c₀).ihArity r) ≍
                Subst.liftN (Fin.append (Fin.append ps' fds) rec0) ((ι.auxCtors a c₀).ihArity r) :=
              congr(Subst.liftN (m := $(by omega)) $hsub _)
            have h1 : Ctx.substN (Fin.append ps' fds) ((ι.auxCtors a c₀).ihArity r)
                  ((ctxCast haEq hbEq (((aux.ctors c₀).ihTele r).instSelf η)){fun j => (⟦rls j⟧ : Level ℓ)}) =
                Ctx.substN (Fin.append (Fin.append ps' fds) rec0) ((ι.auxCtors a c₀).ihArity r)
                  ((((aux.ctors c₀).ihTele r).instSelf η){fun j => (⟦rls j⟧ : Level ℓ)}) :=
              eq_of_heq (congr(Ctx.substN (m := $(by omega)) $hsub _
                $(ctxCast_instL_heq haEq hbEq (fun j => (⟦rls j⟧ : Level ℓ)) (((aux.ctors c₀).ihTele r).instSelf η))))
            have h2 : (fun i => Expr.subst
                  (Subst.liftN (Fin.append ps' fds) ((ι.auxCtors a c₀).ihArity r))
                  (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (exprCast hbEq (((aux.ctors c₀).ihIndices r i).instSelf η)))) =
                (fun i => Expr.subst
                  (Subst.liftN (Fin.append (Fin.append ps' fds) rec0) ((ι.auxCtors a c₀).ihArity r))
                  (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) (((aux.ctors c₀).ihIndices r i).instSelf η))) := by
              funext i
              exact eq_of_heq (congr(Expr.subst (m := $(by omega)) $hsubLift
                $(exprCast_instL_heq hbEq (fun j => (⟦rls j⟧ : Level ℓ)) (((aux.ctors c₀).ihIndices r i).instSelf η))))
            rw [h1, h2]
          rw [← hrewrite trueProjs, ← hihEq₁] at hT ⊢
          rw [← hrewrite projExprs, ← hihEq₂]
          refine Defeq.subst_congr_or_eq hE hΓ (fun v => ?_) hT
          cases v using Fin.addCases with
          | left u =>
            cases u using Fin.addCases with
            | left w => exact .inl (by simp)
            | right _ =>
              simp only [Fin.append_left, Fin.append_right]
              generalize (ι.auxCtors a c₀).ihFieldPos r = fp
              cases fp using Fin.addCases with
              | left f =>
                simp only [Fin.append_left]
                exact .inr (htf f)
              | right rf => exact absurd rf.isLt (by omega)
          | right f =>
            cases f using Fin.addCases with
            | left p => exact .inl (by simp)
            | right f' =>
              simp only [Fin.append_right]
              exact .inr (htf f')
        have hminRep : Val.Rep E Γ (vmins[kI.minorIdx (.inr a.val) 0]'hmi0)
            (mins' (.inr a) c₀) := by
          simpa [hmi_eq] using hdmins (.inr a) c₀
        obtain ⟨hs₅, e1, he1, hdef1⟩ := array_foldlM_apply_sound hE ih hs₄ hΓ hminRep hprojsSz hprojsRep hr1
        obtain ⟨hs₆, e2, he2, hdef2⟩ := array_foldlM_apply_sound hE ih hs₅ hΓ he1 hihsSz' hrihs hr2
        obtain ⟨hs₇, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hs₆ hΓ he2 hlen hsp hfold
        have hheadRed : ∀ {T}, E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' : T →
            E[Γ] ⊢ .recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj' ≡ e2 : T := by
          intro T hT
          have h1 := hrecMaj hT
          have h2 := WHRed.structAuxIota_defeq (c := c₀) hst_a hE hΓ h1.right
          have hrecEq : (fun f => hst_a.no_recursive.elim (f.cast harity_eq.2.symm)) = rec0 :=
            funext fun f => absurd f.isLt (by omega)
          rw [hrecEq] at h2
          have hiota_eq : (E.get η).block.auxIotaRhs η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' a c₀ trueProjs rec0 =
              ((mins' (.inr a) c₀).apps trueProjs).apps
                (fun r => (aux.ctors c₀).iotaIH η (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' trueProjs rec0 r) := by
            unfold Inductive.auxIotaRhs Inductive.auxIotaIHs
            rw [expr_apps_zero_eq hnr0]
          rw [hiota_eq] at h2
          have h3 := apps_congr_defeq hE hΓ
            (fun h =>
              have h' := apps_congr_defeq hE hΓ (fun h₀ => h₀) (fun f {_} hf => hprojCongr f hf) h
              h'.trans (hdef1 _ h'.right))
            (fun r {_} hr =>
              have h' := hihCongr r hr
              h'.trans (hdefihs r _ h'.right)) h2.right
          exact h1.trans (h2.trans (h3.trans (hdef2 T h3.right)))
        have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' : T →
            E[Γ] ⊢ applySpine (.recr η (.inr a) (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj') sp' ≡ r' : T := fun T hT =>
          have h1 := applySpine_head_defeq hE hΓ (fun h => hheadRed h) hT
          h1.trans (hdefr' T h1.right)
        obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₇ hΓ hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
        exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩

private theorem whnf_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (ih : FuelSound kE ka E ℓ fuel) :
    ∀ {unfoldDelta : Bool} {d : Nat} {v w : Val} {st st' : Store},
      StoreInv E ℓ st →
      whnfM kE ka ℓ (fuel + 1) unfoldDelta d v st = some (w, st') →
      WhnfPost E ℓ d v w ∧ StoreInv E ℓ st' := by
  intro unfoldDelta d v w st st' hst hw
  unfold whnfM at hw
  refine withCache_sound hst (fun s w₀ hs h => hs.2.1 unfoldDelta d v w₀ h)
    (fun s w₀ hs hp => hs.insertWhnf hp) ?_ ?_ hw
  · refine (?_ : StorePres (StoreInv E ℓ) _).pres
    cases v with
    | sort _ | lam _ _ _ | pi _ _ _ | lamType _ _ _ => store_pres ih
    | neutral vh vsp =>
      cases vh with
      | recr pos sNat fls fl vps vms vmins vis vmaj =>
        dsimp only
        cases kE[pos]? with
        | some ent =>
          cases ent with
          | «inductive» kI =>
            cases sNat with
            | inl s₀ => exact whnfRecrPrimary_pres ih
            | inr a =>
              dsimp only
              cases kI.auxSorts[a]? with
              | none => store_pres ih
              | some kaux =>
                dsimp only
                cases kE[kaux.containerPos]? with
                | some entA =>
                  cases entA with
                  | «inductive» kIa => exact whnfRecrAux_pres ih
                  | _ => exact StorePres.pure _
                | none => exact StorePres.pure _
          | _ => exact StorePres.pure _
        | none => exact StorePres.pure _
      | var _ _ | ind _ _ _ _ _ | ctor _ _ _ _ _ _ _ | quot _ _ _ _ | quotMk _ _ _ _ _ | natLit _ _ =>
        exact StorePres.pure _
      | const pos fls =>
        refine ⟨fun w₀ s₀ s₁ hs₀ hw₀ => ?_⟩
        dsimp only at hw₀
        have hfb : ∀ sF, StoreInv E ℓ sF →
            (if unfoldDelta = true then
              match kE[pos]? with
              | some (.def _ _ val _) =>
                (do
                  let vb ← evalM kE ka ℓ fuel val (VEnv.mk fls [])
                  let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vb vsp
                  whnfM kE ka ℓ fuel unfoldDelta d v') sF
              | _ => some (.neutral (.const pos fls) vsp, sF)
            else some (.neutral (.const pos fls) vsp, sF)) = some (w₀, s₁) → StoreInv E ℓ s₁ := by
          intro sF hsF h
          exact (by store_pres ih : StorePres (StoreInv E ℓ) (fun s =>
            if unfoldDelta = true then
              match kE[pos]? with
              | some (.def _ _ val _) =>
                (do
                  let vb ← evalM kE ka ℓ fuel val (VEnv.mk fls [])
                  let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vb vsp
                  whnfM kE ka ℓ fuel unfoldDelta d v') s
              | _ => some (.neutral (.const pos fls) vsp, s)
            else some (.neutral (.const pos fls) vsp, s))).pres w₀ sF s₁ hsF h
        split at hw₀; swap; · exact hfb s₀ hs₀ hw₀
        cases hnp : ka.natPos? with
        | none => rw [hnp] at hw₀; exact hfb s₀ hs₀ hw₀
        | some natPos =>
          cases hsp2 : splitFirstTwoArgs vsp with
          | none => rw [hnp, hsp2] at hw₀; exact hfb s₀ hs₀ hw₀
          | some p2 =>
            rcases p2 with ⟨va, vb, rest⟩
            rw [hnp, hsp2] at hw₀; dsimp only at hw₀
            cases hwa : whnfM kE ka ℓ fuel true d va s₀ with
            | none => rw [hwa] at hw₀; exact hfb s₀ hs₀ hw₀
            | some qa =>
              rw [hwa] at hw₀; dsimp only at hw₀
              have hsa := ih.whnf_inv hs₀ hwa
              cases hva : valToNat? natPos qa.1 with
              | none => rw [hva] at hw₀; exact hfb qa.2 hsa hw₀
              | some a =>
                rw [hva] at hw₀; dsimp only at hw₀
                cases hwb : whnfM kE ka ℓ fuel true d vb qa.2 with
                | none => rw [hwb] at hw₀; exact hfb qa.2 hsa hw₀
                | some qb =>
                  rw [hwb] at hw₀; dsimp only at hw₀
                  have hsb := ih.whnf_inv hsa hwb
                  cases hvb : valToNat? natPos qb.1 with
                  | none => rw [hvb] at hw₀; exact hfb qb.2 hsb hw₀
                  | some b =>
                    rw [hvb] at hw₀; dsimp only at hw₀
                    cases hev : ka.evalBinOp pos a b with
                    | none => rw [hev] at hw₀; exact hfb qb.2 hsb hw₀
                    | some out =>
                      rw [hev] at hw₀; dsimp only at hw₀
                      exact (by store_pres ih : StorePres (StoreInv E ℓ) _).pres w₀ qb.2 s₁ hsb hw₀
      | structProj _ _ _ _ _ _ | quotLift _ _ _ _ _ _ _ _ _ | quotInd _ _ _ _ _ _ _ | strLit _ _ | proj _ _ _ _ _ =>
        dsimp only; store_pres ih
  · intro w₀ s' hw Γ e hΓ hv ht0
    cases hv with
    | sort hl => obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, .sort hl, fun _ h => h⟩
    | lam hρ hd hb => obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, .lam hρ hd hb, fun _ h => h⟩
    | pi hρ hd hb => obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, .pi hρ hd hb, fun _ h => h⟩
    | lamType hvd hρ hb hbt =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, .lamType hvd hρ hb hbt, fun _ h => h⟩
    | @neutral vh vsp h' sp' hhd hlen hsp =>
      have hvRep : Val.Rep E Γ (.neutral vh vsp) (applySpine h' sp') := .neutral hhd hlen hsp
      obtain ⟨T0, hT0⟩ := ht0
      obtain ⟨Th, hheadTy⟩ := applySpine_head_typed hT0
      cases hhd with
      | var hlt hty heq =>
        obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
      | ind hs hlu hls hdls hps hdps his hdis =>
        obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
      | ctor hs hc hlu hls hdls hps hdps hfds hdfds hrec hdrec =>
        obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
      | quot hlu hl hα hr =>
        obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
      | quotMk hlu hl hα hr ha =>
        obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
      | natLit hlu =>
        obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
      | @strLit spStr str ηNat ηList ηChar ηOfNat ηOfList hN hL hC hON hOL =>
        dsimp only at hw
        split at hw; swap
        · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
        obtain ⟨ve, s₁, hev, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨v', s₂, hfold, hw⟩ := storeM_bind_eq_some hw
        have hs₁ := ih.eval_inv hst hev
        have hdenExp := spStr.expand_denotes (E := E) (ℓ := 0) (k := 0) hN hL hC hON hOL str
        obtain ⟨re, hre, hdefe⟩ := ih.eval hst hΓ hdenExp (EnvRep.of_nil (rls := Fin.elim0) rfl (fun j => j.elim0)) hev
        obtain ⟨hs₂, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hs₁ hΓ hre hlen hsp hfold
        have hstep1 : ∀ T, E[Γ] ⊢ applySpine (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str) sp' : T →
            E[Γ] ⊢ applySpine (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str) sp' ≡ r' : T := fun T hT => by
          have hhead : ∀ {Th'}, E[Γ] ⊢ Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str : Th' →
              E[Γ] ⊢ Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str ≡ re : Th' := fun h => by
            have hcl := strLit_instL_subst_eq (fun j : Fin 0 => (⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧ : Level ℓ))
              (Fin.elim0 : Subst ζ ℓ 0 d) ηNat ηList ηChar ηOfNat ηOfList str
            have h1 := hdefe _ (by rw [hcl]; exact h)
            rwa [hcl] at h1
          have h1 := applySpine_head_defeq hE hΓ hhead hT
          exact h1.trans (hdefr' T h1.right)
        obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₂ hΓ hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
        exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
      | @proj pu pos s ι η ηU hs c hi lsP vP psP fieldIdxNat fieldIdx vmaj maj' hluU hlu hfi hOK hdmaj =>
        obtain ⟨majV, s₁, hmajW, hw⟩ := storeM_bind_eq_some hw
        have hs₁ := ih.whnf_inv hst hmajW
        have hmajTy0 : ∃ Tm, E[Γ] ⊢ maj' : Tm := by
          have ⟨_, _, _, _, _, _, _, _, _, _, hm, _, _⟩ := Defeq.recr_inv hheadTy
          exact ⟨_, hm.right⟩
        obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.whnf hst hΓ hdmaj hmajTy0 hmajW
        split at hw; swap
        · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i pos' s' c' fls₂ vps₂ vfds vrec
        split at hw; swap
        · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i hmatch
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        obtain ⟨⟨hpeq, hseq⟩, hceq⟩ := hmatch
        subst pos'; subst s'; subst hceq
        cases hrmaj with | @neutral _ _ _ spM hhd' hlen_m _ =>
        cases spM with | cons _ _ => simp at hlen_m | nil =>
        cases hhd' with | @ctor _ _ _ _ _ _ _ _ _ rls₂ ps₂' hs' hc' fds' rec' hlu' hls₂ hdls₂ hps₂ hdps₂ hfds₂ hdfds₂ hrec₂ hdrec₂ =>
        have hpair := Option.some.inj (hlu'.symm.trans hlu)
        cases hpair
        obtain rfl := hOK.ctorUnique ⟨0, hc'⟩
        subst hfi
        have hfieldStep : ∃ vf, Val.Rep E Γ vf (fieldIdx.elim fds' rec') ∧
            (do let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vf vsp
                whnfM kE ka ℓ fuel unfoldDelta d v') s₁ = some (w₀, s') := by
          cases fieldIdx with
          | inl f =>
            have hf_lt : f.val < vfds.size := by rw [hfds₂]; exact f.isLt
            dsimp only [Sum.map, Sum.elim, Function.comp] at hw
            rw [Array.getElem?_eq_getElem hf_lt] at hw
            exact ⟨vfds[f.val], hdfds₂ f, hw⟩
          | inr r =>
            have hr_lt : r.val < vrec.size := by rw [hrec₂]; exact r.isLt
            dsimp only [Sum.map, Sum.elim, Function.comp] at hw
            rw [Array.getElem?_eq_getElem hr_lt] at hw
            exact ⟨vrec[r.val], hdrec₂ r, hw⟩
        obtain ⟨vf, hvfRep, hw⟩ := hfieldStep
        obtain ⟨v', s₂, hfold, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨hs₂, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hs₁ hΓ hvfRep hlen hsp hfold
        have hstep1 : ∀ T, E[Γ] ⊢ applySpine (canonicalProjTerm E η ηU ⟨s, hs⟩ ⟨0, hc'⟩ hi lsP vP psP fieldIdx maj') sp' : T →
            E[Γ] ⊢ applySpine (canonicalProjTerm E η ηU ⟨s, hs⟩ ⟨0, hc'⟩ hi lsP vP psP fieldIdx maj') sp' ≡ r' : T := fun T hT => by
          have hhead : ∀ {Th'}, E[Γ] ⊢ canonicalProjTerm E η ηU ⟨s, hs⟩ ⟨0, hc'⟩ hi lsP vP psP fieldIdx maj' : Th' →
              E[Γ] ⊢ canonicalProjTerm E η ηU ⟨s, hs⟩ ⟨0, hc'⟩ hi lsP vP psP fieldIdx maj' ≡ fieldIdx.elim fds' rec' : Th' := fun h => by
            have hB := hE.inductiveWF η
            have ⟨ps₁, _, _, is₁, _, _, hps₁, _, _, _, hmaj₁, _, _⟩ := Defeq.recr_inv h
            have hpsu : ∀ q, E[Γ] ⊢ psP q : (E.get η).block.paramType lsP psP q := fun q => hB.paramType_conv q hps₁
            have his₁ : is₁ = hi.elim := funext hi.elim
            rw [Inductive.sortType_inl, his₁] at hmaj₁
            have hmajTy : E[Γ] ⊢ maj' : .ind η ⟨s, hs⟩ lsP psP hi.elim :=
              (TypeEq.ofDefEq (Defeq.indDF hps₁ hi.elim)).conv hmaj₁.right
            have hmeq : E[Γ] ⊢ maj' ≡ .ctor η ⟨s, hs⟩ ⟨0, hc'⟩ (fun j => ⟦rls₂ j⟧) ps₂' fds' rec' :
                .ind η ⟨s, hs⟩ lsP psP hi.elim := hdefmaj _ hmajTy
            have ⟨psC, fdsC, recC, hpsC, hfdsC, hrecC, _, htyC⟩ := Defeq.ctor_inv hmeq.right
            have htyDef := typeEq_sort_left hE hΓ htyC (.indDF hpsu hi.elim)
            have ⟨hlevEq, hpsEq, _⟩ := Defeq.ind_inj hE hΓ htyDef
            have hpsC_to_P : ∀ q, E[Γ] ⊢ psC q ≡ psP q : (E.get η).block.paramType (fun j => ⟦rls₂ j⟧) psC q := fun q =>
              Defeq.retype hE hΓ (hpsEq q).choose_spec.symm (hpsC q).left
            have hctorEq : E[Γ] ⊢ .ctor η ⟨s, hs⟩ ⟨0, hc'⟩ lsP ps₂' fds' rec' ≡
                .ctor η ⟨s, hs⟩ ⟨0, hc'⟩ lsP psP fds' rec' : .ind η ⟨s, hs⟩ lsP psP hi.elim := by
              subst hlevEq
              have hleft := Defeq.ctorDF hpsC hfdsC hrecC
                (fun f => hB.ordinaryFieldExpr_congr _ _ f hpsC (fun g _ => hfdsC g))
                (fun f => (hB.recursiveFieldExpr_congr _ _ f hpsC hfdsC).choose_spec)
                (Defeq.indDF hpsC fun i => hB.targetIndex_congr _ _ i hpsC hfdsC)
              have hright := Defeq.ctorDF hpsC_to_P hfdsC hrecC
                (fun f => hB.ordinaryFieldExpr_congr _ _ f hpsC_to_P (fun g _ => hfdsC g))
                (fun f => (hB.recursiveFieldExpr_congr _ _ f hpsC_to_P hfdsC).choose_spec)
                (Defeq.indDF hpsC_to_P fun i => hB.targetIndex_congr _ _ i hpsC_to_P hfdsC)
              exact Defeq.retype hE hΓ (hleft.symm.trans hright) hmeq.right
            have hmeq' : E[Γ] ⊢ maj' ≡ .ctor η ⟨s, hs⟩ ⟨0, hc'⟩ lsP psP fds' rec' :
                .ind η ⟨s, hs⟩ lsP psP hi.elim := by
              have hmeq1 : E[Γ] ⊢ maj' ≡ .ctor η ⟨s, hs⟩ ⟨0, hc'⟩ lsP ps₂' fds' rec' :
                  .ind η ⟨s, hs⟩ lsP psP hi.elim := hlevEq ▸ hmeq
              exact hmeq1.trans hctorEq
            have hcongr := hOK.congr hE hpsu hmeq'
            have hiota := hOK.iota hE hΓ hpsu hmeq'.right
            exact Defeq.retype hE hΓ (hcongr.trans (Defeq.retype hE hΓ hiota hcongr.right)) h
          have h1 := applySpine_head_defeq hE hΓ hhead hT
          exact h1.trans (hdefr' T h1.right)
        obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₂ hΓ hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
        exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
      | @const pos nlevels kind η fls rls hlu hls hdls =>
        dsimp only at hw
        have hfallback : ∀ sF, StoreInv E ℓ sF →
            (if unfoldDelta = true then
              match kE[pos]? with
              | some (.def _ _ val _) =>
                (do
                  let vb ← evalM kE ka ℓ fuel val (VEnv.mk fls [])
                  let v' ← foldrSpineMStore (applyM kE ka ℓ fuel) vb vsp
                  whnfM kE ka ℓ fuel unfoldDelta d v') sF
              | _ => some (.neutral (.const pos fls) vsp, sF)
            else some (.neutral (.const pos fls) vsp, sF)) = some (w₀, s') →
            ∃ r : Expr ζ ℓ d, Val.Rep E Γ w₀ r ∧
              ∀ T, E[Γ] ⊢ applySpine (.const η fun j => ⟦rls j⟧) sp' : T →
                E[Γ] ⊢ applySpine (.const η fun j => ⟦rls j⟧) sp' ≡ r : T := by
          intro sF hsF hwf
          split at hwf; swap
          · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hwf; exact ⟨_, hvRep, fun _ h => h⟩
          cases hget : kE[pos]? with
          | none => rw [hget] at hwf; obtain ⟨rfl, _⟩ := storeM_pure_eq_some hwf; exact ⟨_, hvRep, fun _ h => h⟩
          | some ent =>
            rw [hget] at hwf
            cases ent with
            | «def» nl ty val height =>
              obtain ⟨η', hlu', _, hvalDen⟩ := hkE.getDef hget
              have hpair := Option.some.inj (hlu'.symm.trans hlu)
              cases hpair
              obtain ⟨vb, s₁, hev, hwf⟩ := storeM_bind_eq_some hwf
              obtain ⟨v', s₂, hfold, hwf⟩ := storeM_bind_eq_some hwf
              have hs₁ := ih.eval_inv hsF hev
              obtain ⟨rb, hrb, hdefb⟩ := ih.eval hsF hΓ hvalDen (EnvRep.of_nil hls hdls) hev
              obtain ⟨hs₂, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hs₁ hΓ hrb hlen hsp hfold
              have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.const η fun j => ⟦rls j⟧) sp' : T →
                  E[Γ] ⊢ applySpine (.const η fun j => ⟦rls j⟧) sp' ≡ r' : T := fun T hT => by
                have hdelta : ∀ {Th'}, E[Γ] ⊢ .const η (fun j => ⟦rls j⟧) : Th' →
                    E[Γ] ⊢ .const η (fun j => ⟦rls j⟧) ≡ rb : Th' := fun h => by
                  have h1 := WHRed.delta_defeq hE h
                  have hsub := Expr.subst_closed ((E.get η).defValue.instL fun j => ⟦rls j⟧) (Fin.elim0 : Subst ζ ℓ 0 d)
                  have h2 := hdefb _ (by rw [hsub]; exact h1.right)
                  rw [hsub] at h2
                  exact h1.trans h2
                have h1 := applySpine_head_defeq hE hΓ hdelta hT
                exact h1.trans (hdefr' T h1.right)
              obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₂ hΓ hr' ⟨T0, (hstep1 T0 hT0).right⟩ hwf
              exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
            | _ => obtain ⟨rfl, _⟩ := storeM_pure_eq_some hwf; exact ⟨_, hvRep, fun _ h => h⟩
        split at hw; swap
        · exact hfallback st hst hw
        rename_i hbinCond
        simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hbinCond
        obtain ⟨_, hfls0⟩ := hbinCond
        have hnl0 : nlevels = 0 := by omega
        subst hnl0
        cases hnp : ka.natPos? with
        | none => rw [hnp] at hw; exact hfallback st hst hw
        | some natPos =>
          cases hsp2 : splitFirstTwoArgs vsp with
          | none => rw [hnp, hsp2] at hw; exact hfallback st hst hw
          | some p2 =>
            rcases p2 with ⟨va, vb, rest⟩
            rw [hnp, hsp2] at hw; dsimp only at hw
            have hvspEq : vsp = rest ++ [vb, va] := splitFirstTwoArgs_eq hsp2
            cases hwa : whnfM kE ka ℓ fuel true d va st with
            | none => rw [hwa] at hw; exact hfallback st hst hw
            | some qa =>
              rw [hwa] at hw; dsimp only at hw
              have hsa := ih.whnf_inv hst hwa
              cases hva : valToNat? natPos qa.1 with
              | none => rw [hva] at hw; exact hfallback qa.2 hsa hw
              | some a =>
                rw [hva] at hw; dsimp only at hw
                cases hwb : whnfM kE ka ℓ fuel true d vb qa.2 with
                | none => rw [hwb] at hw; exact hfallback qa.2 hsa hw
                | some qb =>
                  rw [hwb] at hw; dsimp only at hw
                  have hsb := ih.whnf_inv hsa hwb
                  cases hvb : valToNat? natPos qb.1 with
                  | none => rw [hvb] at hw; exact hfallback qb.2 hsb hw
                  | some b =>
                    rw [hvb] at hw; dsimp only at hw
                    cases hev : ka.evalBinOp pos a b with
                    | none => rw [hev] at hw; exact hfallback qb.2 hsb hw
                    | some out =>
                      rw [hev] at hw; dsimp only at hw
                      obtain ⟨ηNat, hluNat⟩ := hka.nat natPos hnp
                      have hlen' : sp'.length = rest.length + 2 := by
                        rw [← hlen, hvspEq, List.length_append]; rfl
                      let rest' : List (Expr ζ ℓ d) := sp'.take rest.length
                      let b' : Expr ζ ℓ d := sp'[rest.length]'(by omega)
                      let a' : Expr ζ ℓ d := sp'[rest.length + 1]'(by omega)
                      have hsp'Eq : sp' = rest' ++ [b', a'] := by
                        apply List.ext_getElem (by simp [rest', hlen'])
                        intro i hi1 hi2
                        by_cases hlt : i < rest.length
                        · rw [List.getElem_append_left (by simp [rest']; omega)]
                          simp [rest']
                        · rw [List.getElem_append_right (by simp [rest']; omega)]
                          have hsz : rest'.length = rest.length := by simp [rest']; omega
                          by_cases heqi : i = rest.length
                          · subst heqi; simp [hsz, b']
                          · have heqi2 : i = rest.length + 1 := by omega
                            subst heqi2; simp [hsz, a']
                      have hrestLen : rest.length = rest'.length := by simp [rest']; omega
                      have hrestRep : ∀ (i : Nat) (hi : i < rest.length),
                          Val.Rep E Γ rest[i] (rest'[i]'(hrestLen ▸ hi)) := fun i hi => by
                        have h := hsp i (by rw [hvspEq, List.length_append]; omega)
                        have hv1 : vsp[i]'(by rw [hvspEq, List.length_append]; omega) = rest[i] := by
                          simp [hvspEq, List.getElem_append_left hi]
                        have hs1 : sp'[i]'(by omega) = rest'[i]'(hrestLen ▸ hi) := by
                          simp [rest']
                        rwa [hv1, hs1] at h
                      have haRep : Val.Rep E Γ va a' := by
                        have h := hsp (rest.length + 1) (by simp [hvspEq])
                        have hv1 : vsp[rest.length + 1]'(by simp [hvspEq]) = va := by
                          simp [hvspEq, List.getElem_append_right (by omega : rest.length ≤ rest.length + 1)]
                        rwa [hv1] at h
                      have hbRep : Val.Rep E Γ vb b' := by
                        have h := hsp rest.length (by simp [hvspEq])
                        have hv1 : vsp[rest.length]'(by simp [hvspEq]) = vb := by
                          simp [hvspEq, List.getElem_append_right (Nat.le_refl _)]
                        rwa [hv1] at h
                      have hlv0 : (fun j : Fin 0 => (⟦rls j⟧ : Level ℓ)) = ![] := funext fun j => j.elim0
                      have hspApp : applySpine (.const η fun j => ⟦rls j⟧) sp' =
                          applySpine (Expr.op₂ η a' b') rest' := by
                        rw [hsp'Eq, applySpine_append, hlv0]; rfl
                      have ⟨Top0, hopTy0⟩ := applySpine_head_typed (hspApp ▸ hT0)
                      have ⟨_, _, hop1Ty0, hbTy0, _⟩ := Defeq.app_inv hopTy0
                      have ⟨_, _, _, haTy0, _⟩ := Defeq.app_inv hop1Ty0
                      obtain ⟨ra, hra, hdefa⟩ := ih.whnf hst hΓ haRep ⟨_, haTy0⟩ hwa
                      obtain ⟨rb, hrb, hdefb⟩ := ih.whnf hsa hΓ hbRep ⟨_, hbTy0⟩ hwb
                      have hraEq := valToNat_sound hluNat hra hva
                      have hrbEq := valToNat_sound hluNat hrb hvb
                      subst hraEq; subst hrbEq
                      obtain ⟨res', hresRep, hresEq⟩ := evalAccelBinOpVal_rep hE hΓ hka hnp hluNat hlu hev
                      obtain ⟨v', s₂, hfold, hw⟩ := storeM_bind_eq_some hw
                      obtain ⟨hs₂, r', hr', hdefr'⟩ :=
                        foldrSpineM_apply_sound hE ih hsb hΓ hresRep hrestLen hrestRep hfold
                      have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.const η fun j => ⟦rls j⟧) sp' : T →
                          E[Γ] ⊢ applySpine (.const η fun j => ⟦rls j⟧) sp' ≡ r' : T := fun T hT => by
                        rw [hspApp] at hT ⊢
                        have hhead : ∀ {Th'}, E[Γ] ⊢ Expr.op₂ η a' b' : Th' →
                            E[Γ] ⊢ Expr.op₂ η a' b' ≡ res' : Th' := fun h => by
                          have ⟨_, _, hf1, hb1, hTb⟩ := Defeq.app_inv h
                          have ⟨_, _, hf0, ha1, hTa⟩ := Defeq.app_inv hf1
                          have ⟨_, hπ0⟩ := hf0.regular
                          have ⟨⟨_, hA0⟩, ⟨_, hB0⟩⟩ := hπ0.forallE_inv
                          have haEq := hdefa _ ha1
                          have hop1Eq : E[Γ] ⊢ .app (.const η ![]) a' ≡ .app (.const η ![]) (Expr.natLit ηNat a) : _ :=
                            hTa.symm.conv (.appDF hA0 hB0 hf0 haEq (hB0.inst_congr haEq))
                          have ⟨_, hπ1⟩ := hop1Eq.regular
                          have ⟨⟨_, hA1⟩, ⟨_, hB1⟩⟩ := hπ1.forallE_inv
                          have hbEq := hdefb _ hb1
                          have hop2Eq : E[Γ] ⊢ Expr.op₂ η a' b' ≡ Expr.op₂ η (Expr.natLit ηNat a) (Expr.natLit ηNat b) : _ :=
                            hTb.symm.conv (.appDF hA1 hB1 hop1Eq hbEq (hB1.inst_congr hbEq))
                          exact hop2Eq.trans (hresEq _ hop2Eq.right)
                        have h1 := applySpine_head_defeq hE hΓ hhead hT
                        exact h1.trans (hdefr' T h1.right)
                      obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₂ hΓ hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
                      exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
      | @structProj pos s f ι η hs c hstS hf fls vps vmaj rls ps' maj' hlu hls hdls hps hdps hdmaj =>
        obtain ⟨majV, s₁, hmajW, hw⟩ := storeM_bind_eq_some hw
        have hs₁ := ih.whnf_inv hst hmajW
        have hmajTy0 : ∃ Tm, E[Γ] ⊢ maj' : Tm := by
          rw [hstS.projTerm_eq_recr] at hheadTy
          have ⟨_, _, _, _, _, _, _, _, _, _, hm, _, _⟩ := Defeq.recr_inv hheadTy
          exact ⟨_, hm.right⟩
        obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.whnf hst hΓ hdmaj hmajTy0 hmajW
        split at hw; swap
        · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i pos' s' c' fls₂ vps₂ vfds vrec
        split at hw; swap
        · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i hmatch
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        obtain ⟨⟨hpeq, hseq⟩, hceq⟩ := hmatch
        subst pos'; subst s'; subst hceq
        cases hrmaj with | @neutral _ _ _ spM hhd' hlen_m _ =>
        cases spM with | cons _ _ => simp at hlen_m | nil =>
        cases hhd' with | @ctor _ _ _ _ _ _ _ _ _ _ _ hs' hc' fds' _ hlu' hls₂ hdls₂ hps₂ hdps₂ hfds₂ hdfds₂ hrec₂ hdrec₂ =>
        have hpair := Option.some.inj (hlu'.symm.trans hlu)
        cases hpair
        obtain rfl := hstS.ctor_unique ⟨0, hc'⟩
        have hf_lt : f < vfds.size := by rw [hfds₂]; exact hf
        simp only [Array.getElem?_eq_getElem hf_lt] at hw
        obtain ⟨v', s₂, hfold, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨hs₂, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hs₁ hΓ (hdfds₂ ⟨f, hf⟩) hlen hsp hfold
        have hstep1 : ∀ T, E[Γ] ⊢ applySpine (hstS.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj') sp' : T →
            E[Γ] ⊢ applySpine (hstS.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj') sp' ≡ r' : T := fun T hT => by
          have hhead : ∀ {Th'}, E[Γ] ⊢ hstS.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj' : Th' →
              E[Γ] ⊢ hstS.projTerm η (fun j => ⟦rls j⟧) ps' ⟨f, hf⟩ maj' ≡ fds' ⟨f, hf⟩ : Th' := fun h => by
            rw [hstS.projTerm_eq_recr] at h
            have h1 := (Frame.recr η (.inl ⟨s, hs⟩) _ _ _ _ _ _).plug_defeq hE hΓ (fun hm => hdefmaj _ hm) h
            dsimp only [Frame.plug, applySpine] at h1
            rw [← hstS.projTerm_eq_recr, ← hstS.projTerm_eq_recr] at h1
            exact h1.trans (hstS.projTerm_ctor_defeq ⟨f, hf⟩ hE hΓ h1.right)
          have h1 := applySpine_head_defeq hE hΓ hhead hT
          exact h1.trans (hdefr' T h1.right)
        obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₂ hΓ hr' ⟨T0, (hstep1 T0 hT0).right⟩ hw
        exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
      | @quotLift pos η fl₁ fl₂ rl₁ rl₂ vα vr vβ vf vh va α' r' β' f' h' a' hlu hl₁ hl₂ hα hr hβ hf hh ha =>
        obtain ⟨qaV, s₁, hqaW, hw⟩ := storeM_bind_eq_some hw
        have hs₁ := ih.whnf_inv hst hqaW
        have haTy0 : ∃ Ta, E[Γ] ⊢ a' : Ta := by
          have ⟨_, _, _, _, _, _, _, _, _, _, _, ha', _⟩ := Defeq.quotLift_prem hheadTy
          exact ⟨_, ha'.right⟩
        obtain ⟨ra, hra, hdefa⟩ := ih.whnf hst hΓ ha haTy0 hqaW
        split at hw; swap
        · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i pos' flq vαq vrq va₀
        split at hw; swap
        · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i hpeq
        simp only [beq_iff_eq] at hpeq; subst pos'
        cases hra with | @neutral _ _ _ spM hhd' hlen_q _ =>
        cases spM with | cons _ _ => simp at hlen_q | nil =>
        cases hhd' with | quotMk hlu' hlq hαq hrq ha₀ =>
        have hpair := Option.some.inj (hlu'.symm.trans hlu)
        cases hpair
        obtain ⟨vr₀, s₂, happ, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨v', s₃, hfold, hw⟩ := storeM_bind_eq_some hw
        have hs₂ := ih.apply_inv hs₁ happ
        obtain ⟨r₀, hr₀, hdefr₀⟩ := ih.apply hs₁ hΓ hf ha₀ happ
        obtain ⟨hs₃, rSp, hrSp, hdefrSp⟩ := foldrSpineM_apply_sound hE ih hs₂ hΓ hr₀ hlen hsp hfold
        have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.quotLift η ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h' a') sp' : T →
            E[Γ] ⊢ applySpine (.quotLift η ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h' a') sp' ≡ rSp : T := fun T hT => by
          have hhead : ∀ {Th'}, E[Γ] ⊢ .quotLift η ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h' a' : Th' →
              E[Γ] ⊢ .quotLift η ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h' a' ≡ r₀ : Th' := fun h => by
            have h1 := (Frame.quotLift η ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h').plug_defeq hE hΓ (fun hm => hdefa _ hm) h
            have h2 := WHRed.quotIota_defeq hE hΓ h1.right
            exact h1.trans (h2.trans (hdefr₀ _ h2.right))
          have h1 := applySpine_head_defeq hE hΓ hhead hT
          exact h1.trans (hdefrSp T h1.right)
        obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₃ hΓ hrSp ⟨T0, (hstep1 T0 hT0).right⟩ hw
        exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
      | @quotInd pos η fl rl vα vr vβ vf va α' r' β' f' a' hlu hl hα hr hβ hf ha =>
        obtain ⟨qaV, s₁, hqaW, hw⟩ := storeM_bind_eq_some hw
        have hs₁ := ih.whnf_inv hst hqaW
        have haTy0 : ∃ Ta, E[Γ] ⊢ a' : Ta := by
          have ⟨_, _, _, _, _, _, _, _, _, ha', _, _⟩ := Defeq.quotInd_prem hheadTy
          exact ⟨_, ha'.right⟩
        obtain ⟨ra, hra, hdefa⟩ := ih.whnf hst hΓ ha haTy0 hqaW
        split at hw; swap
        · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i pos' flq vαq vrq va₀
        split at hw; swap
        · obtain ⟨rfl, _⟩ := storeM_pure_eq_some hw; exact ⟨_, hvRep, fun _ h => h⟩
        rename_i hpeq
        simp only [beq_iff_eq] at hpeq; subst pos'
        cases hra with | @neutral _ _ _ spM hhd' hlen_q _ =>
        cases spM with | cons _ _ => simp at hlen_q | nil =>
        cases hhd' with | quotMk hlu' hlq hαq hrq ha₀ =>
        have hpair := Option.some.inj (hlu'.symm.trans hlu)
        cases hpair
        obtain ⟨vr₀, s₂, happ, hw⟩ := storeM_bind_eq_some hw
        obtain ⟨v', s₃, hfold, hw⟩ := storeM_bind_eq_some hw
        have hs₂ := ih.apply_inv hs₁ happ
        obtain ⟨r₀, hr₀, hdefr₀⟩ := ih.apply hs₁ hΓ hf ha₀ happ
        obtain ⟨hs₃, rSp, hrSp, hdefrSp⟩ := foldrSpineM_apply_sound hE ih hs₂ hΓ hr₀ hlen hsp hfold
        have hstep1 : ∀ T, E[Γ] ⊢ applySpine (.quotInd η ⟦rl⟧ α' r' β' f' a') sp' : T →
            E[Γ] ⊢ applySpine (.quotInd η ⟦rl⟧ α' r' β' f' a') sp' ≡ rSp : T := fun T hT => by
          have hhead : ∀ {Th'}, E[Γ] ⊢ .quotInd η ⟦rl⟧ α' r' β' f' a' : Th' →
              E[Γ] ⊢ .quotInd η ⟦rl⟧ α' r' β' f' a' ≡ r₀ : Th' := fun h => by
            have h1 := (Frame.quotInd η ⟦rl⟧ α' r' β' f').plug_defeq hE hΓ (fun hm => hdefa _ hm) h
            have h2 := WHRed.quotIndIota_defeq hE hΓ h1.right
            exact h1.trans (h2.trans (hdefr₀ _ h2.right))
          have h1 := applySpine_head_defeq hE hΓ hhead hT
          exact h1.trans (hdefrSp T h1.right)
        obtain ⟨r, hr, hdefr⟩ := ih.whnf hs₃ hΓ hrSp ⟨T0, (hstep1 T0 hT0).right⟩ hw
        exact ⟨r, hr, fun T hT => (hstep1 T hT).trans (hdefr T (hstep1 T hT).right)⟩
      | @recr pos sNat ι η s fls fl vps vms vmins vis vmaj rls rl ps' ms' mins' is' maj'
          hlu hs hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj =>
        obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
        subst hs
        dsimp only at hw
        rw [hkI] at hw
        cases s with
        | inl s₀ =>
          exact whnf_recr_primary_step hE ih hst hΓ hlu hden hls hdls hdl hps hdps hms hdms
            hmins hdmins his hdis hdmaj hlen hsp ⟨T0, hT0⟩ hw
        | inr a =>
          have ha_lt : a.val < kI.auxSorts.size := by rw [hden.auxSize]; exact a.isLt
          obtain ⟨kIa, hkIa, _⟩ := hkE.getInd_of_lookup (hden.auxSorts a).containerLookup
          dsimp only [IndSig.sortIdxToSum] at hw
          rw [Array.getElem?_eq_getElem ha_lt] at hw; dsimp only at hw
          rw [hkIa] at hw
          exact whnf_recr_aux_step hE hkE ih hst hΓ hlu hden ha_lt hkIa hls hdls hdl hps hdps hms hdms
            hmins hdmins his hdis hdmaj hlen hsp ⟨T0, hT0⟩ hw

/-! ### Step 4: `inferVal_step` -/

private theorem infer_app_type_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {tf va vr : Val} {st st' : Store}
    (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st)
    (hstep : (match (generalizing := false) tf with
      | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel n body' (ρ'.push va)
      | _ => do
        let wtf ← whnfM kE ka ℓ fuel true n tf
        match wtf with
        | .pi _ ρ' body' => evalM kE ka ℓ fuel body' (ρ'.push va)
        | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel n body' (ρ'.push va)
        | _ => StoreM.fail) st = some (vr, st')) :
    StoreInv E ℓ st' :=
  (show StorePres (StoreInv E ℓ) _ by cases tf <;> store_pres ih).pres vr st st' hst hstep

private theorem infer_app_type {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {tf va vr : Val} {f a Tf : Expr ζ ℓ n} {st st' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (htf : Val.Rep E Γ tf Tf) (hva : Val.Rep E Γ va a)
    (hfTy : E[Γ] ⊢ f : Tf) (happTy : ∃ T, E[Γ] ⊢ .app f a : T)
    (hstep : (match (generalizing := false) tf with
      | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel n body' (ρ'.push va)
      | _ => do
        let wtf ← whnfM kE ka ℓ fuel true n tf
        match wtf with
        | .pi _ ρ' body' => evalM kE ka ℓ fuel body' (ρ'.push va)
        | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel n body' (ρ'.push va)
        | _ => StoreM.fail) st = some (vr, st')) :
    StoreInv E ℓ st' ∧ ∃ T : Expr ζ ℓ n, Val.Rep E Γ vr T ∧ E[Γ] ⊢ .app f a : T := by
  have hst' := infer_app_type_inv ih hst hstep
  refine ⟨hst', ?_⟩
  obtain ⟨Tapp, hTapp⟩ := happTy
  have ⟨A, B, hf₁, ha₁, hres⟩ := Defeq.app_inv hTapp
  have hTf_eq : E[Γ] ⊢ Tf ≡ .forallE A B typ := Defeq.uniqTy hE hΓ hfTy hf₁
  have hTf_ty : ∃ U, E[Γ] ⊢ Tf : U := let ⟨u, hu⟩ := hfTy.regular; ⟨.sort u, hu⟩
  have hlamTypeCase : ∀ {vd : Val} {ρ' : VEnv} {body' : KExpr} {D : Expr ζ ℓ n} {C : Expr ζ ℓ (n + 1)}
      {ℓ₀ k : Nat} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {body'' : Expr ζ ℓ₀ (k + 1)}
      {s₀ s₁ : Store},
      StoreInv E ℓ s₀ →
      Val.Rep E Γ vd D → EnvRep E Γ ρ' ls σ → KExpr.Denotes E ℓ₀ (k + 1) body' body'' →
      E[Γ.snoc D] ⊢ Expr.subst σ.lift (body''.instL fun j => ⟦ls j⟧) : C →
      E[Γ] ⊢ .forallE D C ≡ .forallE A B typ →
      inferOnlyM kE ka ℓ fuel n body' (ρ'.push va) s₀ = some (vr, s₁) →
      ∃ T : Expr ζ ℓ n, Val.Rep E Γ vr T ∧ E[Γ] ⊢ .app f a : T := by
    intro vd ρ' body' D C ℓ₀ k ls σ body'' s₀ s₁ hs₀ _ hρ' hbd' hbodyTy hDC hinf
    have ⟨hDA, hCB⟩ := hDC.forallE_inj hE hΓ
    have haD : E[Γ] ⊢ a : D := hDA.symm.conv ha₁
    have hinstTy : E[Γ] ⊢ (body''.instL fun j => ⟦ls j⟧).subst (σ.extend a) : C.inst a := by
      rw [← Expr.inst_subst_lift]
      exact hbodyTy.inst_congr haD
    obtain ⟨R, hR, hRty⟩ := ih.inferOnly hs₀ hΓ hbd' (hρ'.push hva) ⟨_, hinstTy⟩ hinf
    have hCR : E[Γ] ⊢ C.inst a ≡ R typ := Defeq.uniqTy hE hΓ hinstTy hRty
    have hBC : E[Γ] ⊢ B.inst a ≡ C.inst a typ :=
      (typeEq_inst_congr hCB haD).symm
    exact ⟨R, hR, (hres.trans (hBC.trans hCR)).conv hTapp⟩
  cases tf with
  | lamType vd ρ' body' =>
    cases htf with | lamType hvd hρ' hbd' hbodyTy =>
    exact hlamTypeCase hst hvd hρ' hbd' hbodyTy hTf_eq hstep
  | _ =>
    obtain ⟨w, s₁, hw, hstep⟩ := storeM_bind_eq_some hstep
    have hs₁ := ih.whnf_inv hst hw
    obtain ⟨rw, hrw, hdefw⟩ := ih.whnf hst hΓ htf hTf_ty hw
    have ⟨uTf, huTf⟩ := hfTy.regular
    have hTfW : E[Γ] ⊢ rw ≡ .forallE A B typ :=
      (TypeEq.ofDefEq (hdefw _ huTf)).symm.trans hTf_eq
    cases w with
    | pi dom' ρ' body' =>
      cases hrw with | @pi _ _ _ ℓ₀ k ls σ dom'' body'' hρ' hd' hb' =>
      have ⟨hDA, hCB⟩ := hTfW.forallE_inj hE hΓ
      have haD : E[Γ] ⊢ a : (dom''.instL fun j => ⟦ls j⟧).subst σ := hDA.symm.conv ha₁
      have ⟨_, hπTy⟩ := hTfW.left
      have ⟨_, ⟨wCod, hcodTy⟩⟩ := hπTy.forallE_inv
      have hinstTy : E[Γ] ⊢ (body''.instL fun j => ⟦ls j⟧).subst (σ.extend a) : .sort wCod := by
        rw [← Expr.inst_subst_lift]
        exact hcodTy.inst_congr haD
      obtain ⟨R, hR, hdefR⟩ := ih.eval hs₁ hΓ hb' (hρ'.push hva) hstep
      have hdefR' := hdefR _ hinstTy
      rw [← Expr.inst_subst_lift] at hdefR'
      have hBR : E[Γ] ⊢ B.inst a ≡ R typ := (typeEq_inst_congr hCB haD).symm.trans (.ofDefEq hdefR')
      exact ⟨R, hR, (hres.trans hBR).conv hTapp⟩
    | lamType vd ρ' body' =>
      cases hrw with | lamType hvd hρ' hbd' hbodyTy =>
      exact hlamTypeCase hs₁ hvd hρ' hbd' hbodyTy hTfW hstep
    | _ => exact (storeM_fail_ne_some hstep).elim

private theorem inferVal_foldrSpine {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel d : Nat}
    {Γ : Ctx ζ ℓ 0 d} {h' : Expr ζ ℓ d} {vsp : List Val} {sp' : List (Expr ζ ℓ d)}
    {s₀ s₂ : Store} {th vt₀ : Val} {Th T0 : Expr ζ ℓ d}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hs₀ : StoreInv E ℓ s₀)
    (hΓ : E[Γ] ⊢ ok) (hlen : vsp.length = sp'.length)
    (hsp : ∀ i (hi : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ hi)))
    (hTh : Val.Rep E Γ th Th) (hheadTy : E[Γ] ⊢ h' : Th) (hT0 : E[Γ] ⊢ applySpine h' sp' : T0)
    (hfold' : foldrSpineMStore (fun tf va =>
      match tf with
      | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel d body' (ρ'.push va)
      | _ => do
        let wtf ← whnfM kE ka ℓ fuel true d tf
        match wtf with
        | .pi _ ρ' body' => evalM kE ka ℓ fuel body' (ρ'.push va)
        | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel d body' (ρ'.push va)
        | _ => StoreM.fail) th vsp s₀ = some (vt₀, s₂)) :
    ∃ T : Expr ζ ℓ d, Val.Rep E Γ vt₀ T ∧ E[Γ] ⊢ applySpine h' sp' : T := by
  induction vsp generalizing sp' vt₀ s₂ T0 with
  | nil =>
    cases sp' with
    | nil =>
      simp only [foldrSpineMStore, Option.some.injEq, Prod.mk.injEq] at hfold'
      obtain ⟨rfl, _⟩ := hfold'
      exact ⟨Th, hTh, hheadTy⟩
    | cons _ _ => simp at hlen
  | cons va vsp ihsp =>
    cases sp' with
    | nil => simp at hlen
    | cons a sp' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      unfold foldrSpineMStore at hfold'
      cases hf : foldrSpineMStore _ th vsp s₀ with
      | none => rw [hf] at hfold'; cases hfold'
      | some p =>
        rw [hf] at hfold'
        have ⟨_, _, hft, _, _⟩ := Defeq.app_inv hT0
        have hsp₁ := foldrSpineMStore_inv hs₀ (fun tf va vr sa sb hsa hs => infer_app_type_inv ih hsa hs) hf
        obtain ⟨Tf, hTf, hfTy⟩ := ihsp hlen (fun i hi => hsp (i + 1) (Nat.succ_lt_succ hi)) hft hf
        exact (infer_app_type hE ih hsp₁ hΓ hTf (hsp 0 (Nat.zero_lt_succ _)) hfTy ⟨T0, hT0⟩ hfold').2

private theorem inferVal_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (ih : FuelSound kE ka E ℓ fuel) :
    ∀ {d : Nat} {v vt : Val} {st st' : Store},
      StoreInv E ℓ st →
      inferValM kE ka ℓ (fuel + 1) d v st = some (vt, st') →
      InferValPost E ℓ d v vt ∧ StoreInv E ℓ st' := by
  intro d v vt st st' hst hinf
  unfold inferValM at hinf
  refine withCache_sound hst (fun s vt₀ hs h => hs.2.2.1 d v vt₀ h)
    (fun s vt₀ hs hp => hs.insertInferVal hp) ?_ ?_ hinf
  · refine (?_ : StorePres (StoreInv E ℓ) _).pres; cases v <;> store_pres ih
  · intro vt₀ s' hinf Γ e T0 hΓ hv hT0
    cases hv with
    | sort hl =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      exact ⟨.sort ⟦.succ _⟧, .sort (.succ hl), Defeq.sortDF⟩
    | @lam dom body ρ ℓ₀ k ls σ dom' body' hρ hdd hdb =>
      obtain ⟨vd, s₁, hev, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      have ⟨B, hbody, hπ⟩ := Defeq.lam_inv hT0 hΓ
      have ⟨_, hπTy⟩ := hπ.right
      have ⟨⟨u, hdom⟩, ⟨_, hB⟩⟩ := hπTy.forallE_inv
      obtain ⟨D, hD, hdefD⟩ := ih.eval hst hΓ hdd hρ hev
      have hD_eq := hdefD _ hdom
      have hbody' := Defeq.snocConv hD_eq hbody
      refine ⟨.forallE D B, .lamType hD hρ hdb hbody', ?_⟩
      exact (TypeEq.forallE_dom_congr hE hΓ (.ofDefEq hD_eq) ⟨_, hB⟩).conv (.lamDF hdom hB hB hbody hbody)
    | @pi dom body ρ ℓ₀ k ls σ dom' body' hρ hdd hdb =>
      obtain ⟨td, s₁, htd, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨wu, s₂, hwu, hinf⟩ := storeM_bind_eq_some hinf
      cases wu with | sort u => _ | _ => exact (storeM_fail_ne_some hinf).elim
      obtain ⟨vd, s₃, hvd, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨tb, s₄, htb, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨ww, s₅, hww, hinf⟩ := storeM_bind_eq_some hinf
      cases ww with | sort w => _ | _ => exact (storeM_fail_ne_some hinf).elim
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      have hs₁ := ih.inferOnly_inv hst htd
      have hs₂ := ih.whnf_inv hs₁ hwu
      have hs₃ := ih.eval_inv hs₂ hvd
      have hs₄ := ih.inferOnly_inv hs₃ htb
      have ⟨u₀, w₀, hdom₀, hcod₀, _⟩ := Defeq.forallE_ty_inv hT0
      obtain ⟨Td, hTd, hdomTd⟩ := ih.inferOnly hst hΓ hdd hρ ⟨_, hdom₀⟩ htd
      have ⟨_, hTdReg⟩ := hdomTd.regular
      obtain ⟨ru, hru, hdefu⟩ := ih.whnf hs₁ hΓ hTd ⟨_, hTdReg⟩ hwu
      cases hru with | sort hlu =>
      have hdom_u : E[Γ] ⊢ _ : .sort ⟦_⟧ := (TypeEq.ofDefEq (hdefu _ hTdReg)).conv hdomTd
      obtain ⟨D, hD, hdefD⟩ := ih.eval hs₂ hΓ hdd hρ hvd
      have hD_eq := hdefD _ hdom_u
      have hΓ' : E[Γ.snoc D] ⊢ ok := hΓ.snoc ⟨_, hD_eq.right⟩
      have hcod_D := Defeq.snocConv hD_eq hcod₀
      obtain ⟨Tb, hTb, hcodTb⟩ := ih.inferOnly hs₃ hΓ' hdb (EnvRep.push_fresh hρ hD hD_eq.right) ⟨_, hcod_D⟩ htb
      have ⟨_, hTbReg⟩ := hcodTb.regular
      obtain ⟨rw_, hrw, hdefw⟩ := ih.whnf hs₄ hΓ' hTb ⟨_, hTbReg⟩ hww
      cases hrw with | sort hlw =>
      have hcod_w : E[Γ.snoc D] ⊢ _ : .sort ⟦_⟧ := (TypeEq.ofDefEq (hdefw _ hTbReg)).conv hcodTb
      have hcod_orig := Defeq.snocConv hD_eq.symm hcod_w
      exact ⟨.sort ⟦.imax _ _⟧, .sort (.imax hlu hlw), Defeq.forallEDF hdom_u hcod_orig hcod_orig⟩
    | @lamType vd ρ body D B ℓ₀ k ls σ body' hvd hρ hdb hbodyTy =>
      obtain ⟨td, s₁, htd, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨wu, s₂, hwu, hinf⟩ := storeM_bind_eq_some hinf
      cases wu with | sort u => _ | _ => exact (storeM_fail_ne_some hinf).elim
      obtain ⟨tbt, s₃, htbt, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨tB, s₄, htB, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨ww, s₅, hww, hinf⟩ := storeM_bind_eq_some hinf
      cases ww with | sort w => _ | _ => exact (storeM_fail_ne_some hinf).elim
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      have hs₁ := ih.inferVal_inv hst htd
      have hs₂ := ih.whnf_inv hs₁ hwu
      have hs₃ := ih.inferOnly_inv hs₂ htbt
      have hs₄ := ih.inferVal_inv hs₃ htB
      have ⟨u₀, w₀, hdom₀, hcod₀, _⟩ := Defeq.forallE_ty_inv hT0
      obtain ⟨Td, hTd, hdomTd⟩ := ih.inferVal hst hΓ hvd ⟨_, hdom₀⟩ htd
      have ⟨_, hTdReg⟩ := hdomTd.regular
      obtain ⟨ru, hru, hdefu⟩ := ih.whnf hs₁ hΓ hTd ⟨_, hTdReg⟩ hwu
      cases hru with | sort hlu =>
      have hdom_u : E[Γ] ⊢ _ : .sort ⟦_⟧ := (TypeEq.ofDefEq (hdefu _ hTdReg)).conv hdomTd
      have hΓ' : E[Γ.snoc D] ⊢ ok := hΓ.snoc ⟨_, hdom_u⟩
      obtain ⟨B', hB', hbodyB'⟩ := ih.inferOnly hs₂ hΓ' hdb (EnvRep.push_fresh hρ hvd hdom_u) ⟨_, hbodyTy⟩ htbt
      have ⟨_, hB'Reg⟩ := hbodyB'.regular
      obtain ⟨TB', hTB', hB'TB'⟩ := ih.inferVal hs₃ hΓ' hB' ⟨_, hB'Reg⟩ htB
      have ⟨_, hTB'Reg⟩ := hB'TB'.regular
      obtain ⟨rw_, hrw, hdefw⟩ := ih.whnf hs₄ hΓ' hTB' ⟨_, hTB'Reg⟩ hww
      cases hrw with | sort hlw =>
      have hB'_w : E[Γ.snoc D] ⊢ B' : .sort ⟦_⟧ := (TypeEq.ofDefEq (hdefw _ hTB'Reg)).conv hB'TB'
      have hBB' : E[Γ.snoc D] ⊢ B ≡ B' typ := Defeq.uniqTy hE hΓ' hbodyTy hbodyB'
      have hB_w : E[Γ.snoc D] ⊢ B : .sort ⟦_⟧ := (typeEq_sort_right hE hΓ' hBB' hB'_w).left
      exact ⟨.sort ⟦.imax _ _⟧, .sort (.imax hlu hlw), Defeq.forallEDF hdom_u hB_w hB_w⟩
    | @neutral vh vsp h' sp' hhd hlen hsp =>
      dsimp only at hinf
      obtain ⟨Th0, hheadTy0⟩ := applySpine_head_typed hT0
      obtain ⟨th, s₁, hth, hfold⟩ := storeM_bind_eq_some hinf
      have hfoldSpine : ∀ {s₀ s₂ : Store} {th : Val} {Th : Expr ζ ℓ d},
          StoreInv E ℓ s₀ →
          Val.Rep E Γ th Th → E[Γ] ⊢ h' : Th →
          foldrSpineMStore (fun tf va =>
            match tf with
            | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel d body' (ρ'.push va)
            | _ => do
              let wtf ← whnfM kE ka ℓ fuel true d tf
              match wtf with
              | .pi _ ρ' body' => evalM kE ka ℓ fuel body' (ρ'.push va)
              | .lamType _ ρ' body' => inferOnlyM kE ka ℓ fuel d body' (ρ'.push va)
              | _ => StoreM.fail) th vsp s₀ = some (vt₀, s₂) →
          ∃ T : Expr ζ ℓ d, Val.Rep E Γ vt₀ T ∧ E[Γ] ⊢ applySpine h' sp' : T :=
        fun hs₀ hTh hheadTy hfold' =>
          inferVal_foldrSpine hE ih hs₀ hΓ hlen hsp hTh hheadTy hT0 hfold'
      cases hhd with
      | var hlt hty heq =>
        obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hth
        exact hfoldSpine hst hty (heq.conv (hΓ.var ⟨_, hlt⟩)) hfold
      | @const pos nlevels kind η fls rls hlu hls hdls =>
        obtain ⟨p, hgc, hth⟩ := storeM_ofOption_bind_eq_some hth
        cases p with | mk nl' ty' =>
        obtain ⟨kind', η', hlu', htyDen⟩ := hkE.getConst hgc
        have hpair := Option.some.inj (hlu'.symm.trans hlu)
        cases hpair
        have hs₁ := ih.eval_inv hst hth
        obtain ⟨T, hT, hdefT⟩ := ih.eval hst hΓ htyDen (EnvRep.of_nil hls hdls) hth
        have ⟨u, hu⟩ := (hE.constEntryWF η).constType (Γ := Γ) (fun j => ⟦rls j⟧)
        have hsub := Expr.subst_closed ((E.get η).constType.instL fun j => ⟦rls j⟧) (Fin.elim0 : Subst ζ ℓ 0 d)
        have hdefT' := hdefT _ (by rw [hsub]; exact hu)
        rw [hsub] at hdefT'
        exact hfoldSpine hs₁ hT ((TypeEq.ofDefEq hdefT').conv (Defeq.constDF hu)) hfold
      | @ind pos s ι η fls vps vis rls ps' hs is' hlu hls hdls hps hdps his hdis =>
        obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
        simp only [hkI] at hth
        obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hth
        obtain ⟨rlI, hrlI, heqI⟩ := hden.level
        have ⟨ps₁, is₁, hps₁, his₁, _⟩ := Defeq.ind_inv hheadTy0
        have hty : E[Γ] ⊢ .ind η ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' is' : .sort ⟦rlI.inst rls⟧ := by
          have hlv : (⟦rlI.inst rls⟧ : Level ℓ) = (E.get η).block.level{fun j => (⟦rls j⟧ : Level ℓ)} := by
            rw [← heqI]; exact Level.mk_inst rls rlI
          rw [hlv]
          exact (Defeq.indDF hps₁ his₁).right
        exact hfoldSpine hst (.sort (hrlI.inst hls hdls)) hty hfold
      | @ctor pos s c ι η fls vps vfds vrec rls ps' hs hc fds' rec'
          hlu hls hdls hps hdps hfds hdfds hrec hdrec =>
        obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
        have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs
        have hc_lt : c < (kI.ctors[s]'hs_lt).size := by rw [hden.ctorsRow ⟨s, hs⟩]; exact hc
        simp only [hkI] at hth
        obtain ⟨kc, hkc, hth⟩ := storeM_ofOption_bind_eq_some hth
        rw [Array.getElem?_eq_getElem hs_lt, Option.bind_some, Array.getElem?_eq_getElem hc_lt, Option.some.injEq] at hkc
        subst hkc
        obtain ⟨vis, s₂, hmi, hth⟩ := storeM_bind_eq_some hth
        obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hth
        have hcden := hden.ctors ⟨s, hs⟩ ⟨c, hc⟩
        have hρf := EnvRep.of_reverse_append hls hdls hps hdps hfds hdfds
        obtain ⟨hvis, hs₂, ris, hris, hdefis⟩ := eval_array_sound ih hst hΓ hcden.targetSize hcden.targetIndices hρf hmi
        have hB := hE.inductiveWF η
        have ⟨ps₁, fds₁, _, hps₁, hfds₁, _, _, hctor_inv⟩ := Defeq.ctor_inv hheadTy0
        have hpsu p := hB.paramType_conv p hps₁
        have hfdsu f := (TypeEq.ofDefEq (hB.ordinaryFieldExpr_congr ⟨s, hs⟩ ⟨c, hc⟩ f hps₁ (fun g _ => hfds₁ g))).conv (hfds₁ f).right
        have htis : ∀ i, E[Γ] ⊢ ((((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndices i).instL (fun j => ⟦rls j⟧)).subst (Fin.append ps' fds') ≡ ris i :
            (E.get η).block.indexType (fun j => ⟦rls j⟧) ⟨s, hs⟩ ps'
              (fun k => ((((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndices k).instL (fun j => ⟦rls j⟧)).subst (Fin.append ps' fds')) i := fun i =>
          hdefis i _ (hB.targetIndex_congr ⟨s, hs⟩ ⟨c, hc⟩ i hpsu hfdsu).left
        have hteq : E[Γ] ⊢ .ind η ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps₁ (fun i =>
              ((((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndices i).instL (fun j => ⟦rls j⟧)).subst (Fin.append ps₁ fds₁)) ≡
            .ind η ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' ris typ := by
          have h1 := Defeq.indDF hps₁ (fun i => hB.targetIndex_congr ⟨s, hs⟩ ⟨c, hc⟩ i hps₁ hfds₁)
          have h2 := Defeq.indDF hpsu htis
          exact .ofDefEq (h1.trans h2)
        exact hfoldSpine hs₂
          (.neutral (sp' := []) (.ind hs hlu hls hdls hps hdps hvis hris) rfl (fun _ hi => absurd hi (by simp)))
          ((hctor_inv.trans hteq).conv hheadTy0) hfold
      | @recr pos sNat ι η s fls fl vps vms vmins vis vmaj rls rl ps' ms' mins' is' maj'
          hlu hs hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj =>
        obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
        subst hs
        have hmi_eq : kI.motiveIdx (IndSig.sortIdxToSum s) = ι.motiveIdx s := hden.motiveIdx_eq s
        have hmi_lt : kI.motiveIdx (IndSig.sortIdxToSum s) < vms.size := by
          rw [hmi_eq, hms]; exact ι.motiveIdx_lt s
        simp only [hkI] at hth
        obtain ⟨motive, hmot, hth⟩ := storeM_ofOption_bind_eq_some hth
        rw [Array.getElem?_eq_getElem hmi_lt, Option.some.injEq] at hmot; subst hmot
        obtain ⟨r1, s₂, hr1, hr2⟩ := storeM_bind_eq_some hth
        have hmRep : Val.Rep E Γ (vms[kI.motiveIdx (IndSig.sortIdxToSum s)]'hmi_lt) (ms' s) := by
          simpa [hmi_eq] using hdms s
        obtain ⟨hs₂, e1, he1, hdef1⟩ := array_foldlM_apply_sound hE ih hst hΓ hmRep his hdis hr1
        have hs₁ := ih.apply_inv hs₂ hr2
        obtain ⟨r, hr, hdefr⟩ := ih.apply hs₂ hΓ he1 hdmaj hr2
        have ⟨ps₁, ms₁, _, is₁, maj₁, _, hps₁, hms₁, _, his₁, hmaj₁, hres, hT_inv⟩ := Defeq.recr_inv hheadTy0
        have hres' : E[Γ] ⊢ Inductive.motiveResult (ms' s) is' maj' : .sort ⟦rl⟧ := hres.right
        have h1 : E[Γ] ⊢ .app ((ms' s).apps is') maj' ≡ .app e1 maj' : .sort ⟦rl⟧ :=
          (Frame.app maj').plug_defeq hE hΓ (fun h => hdef1 _ h) hres'
        have h2 := h1.trans (hdefr _ h1.right)
        exact hfoldSpine hs₁ hr ((hT_inv.trans ((TypeEq.ofDefEq hres).trans (.ofDefEq h2))).conv hheadTy0) hfold
      | @structProj pos s f ι η hs c hstS hf fls vps vmaj rls ps' maj' hlu hls hdls hps hdps hdmaj =>
        obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
        have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs
        have h0lt : 0 < ι.nctors ⟨s, hs⟩ := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
        have hc0 : c.val = 0 := congrArg Fin.val (hstS.ctor_unique ⟨0, h0lt⟩).symm
        have hc_lt : 0 < (kI.ctors[s]'hs_lt).size := by rw [hden.ctorsRow ⟨s, hs⟩, ← hc0]; exact c.isLt
        have hcden := hden.ctors ⟨s, hs⟩ c
        have hkc_eq : (kI.ctors[s]'hs_lt)[0]'hc_lt = (kI.ctors[s]'hs_lt)[c.val]'(by rw [hden.ctorsRow ⟨s, hs⟩]; exact c.isLt) := by
          congr 1; exact hc0.symm
        have hf_lt : f < ((kI.ctors[s]'hs_lt)[0]'hc_lt).ordinary.size := by
          rw [hkc_eq, hcden.ordinarySize]; exact hf
        simp only [hkI] at hth
        obtain ⟨kc, hkc, hth⟩ := storeM_ofOption_bind_eq_some hth
        rw [Array.getElem?_eq_getElem hs_lt, Option.bind_some, Array.getElem?_eq_getElem hc_lt, Option.some.injEq] at hkc
        subst hkc
        obtain ⟨fd, hfd, hth⟩ := storeM_ofOption_bind_eq_some hth
        rw [Array.getElem?_eq_getElem hf_lt, Option.some.injEq] at hfd; subst hfd
        let prevProjs := Array.ofFn fun i : Fin f =>
          Val.neutral (.structProj pos s i.val fls vps vmaj) []
        have hs₁ := ih.eval_inv hst hth
        have hprevSz : prevProjs.size = f := by simp [prevProjs]
        have hprevRep : ∀ i : Fin f,
            Val.Rep E Γ (prevProjs[i.val]'(hprevSz.symm ▸ i.isLt))
              (hstS.projTerm η (fun j => ⟦rls j⟧) ps' (i.castLE hf.le) maj') := by
          intro i
          simp only [prevProjs, Array.getElem_ofFn]
          exact .neutral (sp' := []) (.structProj hs hstS (Nat.lt_trans i.isLt hf) hlu hls hdls hps hdps hdmaj) rfl
            (fun _ hi => absurd hi (by simp))
        have hρp := EnvRep.of_reverse_append hls hdls hps hdps hprevSz hprevRep
        have hfdDen : KExpr.Denotes E ι.nlevels (ι.nparams + f)
            (((kI.ctors[s]'hs_lt)[0]'hc_lt).ordinary[f]'hf_lt).type
            (((E.get η).block.ctors ⟨s, hs⟩ c).ordinary ⟨f, hf⟩).type := by
          simpa [hkc_eq] using (hcden.ordinary ⟨f, hf⟩).type
        obtain ⟨T, hT, hdefT⟩ := ih.eval hst hΓ hfdDen hρp hth
        have hB := hE.inductiveWF η
        rw [hstS.projTerm_eq_recr] at hheadTy0
        have ⟨ps₁, _, _, is₁, _, _, hps₁, _, _, _, hmaj₁, _, _⟩ := Defeq.recr_inv hheadTy0
        have hpsu p := hB.paramType_conv p hps₁
        have his₁ : is₁ = hstS.indices := funext hstS.no_indices.elim
        have hmaj_ty : E[Γ] ⊢ maj' : .ind η ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' hstS.indices := by
          rw [Inductive.sortType_inl, his₁] at hmaj₁
          exact (TypeEq.ofDefEq (Defeq.indDF hps₁ (fun i => hstS.no_indices.elim i))).conv hmaj₁.right
        have hprojTy := hstS.projTerm_hasType hB ⟨f, hf⟩ hΓ hpsu hmaj_ty
        rw [hstS.projType_eq] at hprojTy
        have ⟨_, hprojReg⟩ := hprojTy.regular
        have hdefT' := hdefT _ hprojReg
        exact hfoldSpine hs₁ hT ((TypeEq.ofDefEq hdefT').conv hprojTy) hfold
      | quot hlu hl hα hr =>
        obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hth
        have ⟨hαt, hrt⟩ := Defeq.quot_formation_inv hheadTy0
        exact hfoldSpine hst (.sort hl) (Defeq.quotDF hαt hrt) hfold
      | quotMk hlu hl hα hr ha =>
        obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hth
        exact hfoldSpine hst
          (.neutral (sp' := []) (.quot hlu hl hα hr) rfl (fun _ hi => absurd hi (by simp)))
          (hheadTy0.quotMk_inv.conv hheadTy0) hfold
      | quotLift hlu hl₁ hl₂ hα hr hβ hf hh ha =>
        obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hth
        have ⟨_, _, β', _, _, _, _, _, hβ', _, _, _, hT_inv⟩ := Defeq.quotLift_prem hheadTy0
        exact hfoldSpine hst hβ ((hT_inv.trans (.ofDefEq hβ')).conv hheadTy0) hfold
      | quotInd hlu hl hα hr hβ hf ha =>
        have hs₁ := ih.apply_inv hst hth
        obtain ⟨r, hr_, hdefr⟩ := ih.apply hst hΓ hβ ha hth
        have ⟨_, _, β', _, a', _, _, hβ', _, ha', hres, hT_inv⟩ := Defeq.quotInd_prem hheadTy0
        have h1 := hdefr _ hres.right
        exact hfoldSpine hs₁ hr_ ((hT_inv.trans ((TypeEq.ofDefEq hres).trans (.ofDefEq h1))).conv hheadTy0) hfold
      | @natLit np num ηNat hlu =>
        obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hth
        have hrep : Val.Rep E Γ (.neutral (.ind np 0 #[] #[] #[]) []) (Expr.nat ηNat) := by
          have hlv : (fun j : Fin 0 => (⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧ : Level ℓ)) = ![] :=
            funext fun j => j.elim0
          have h0 : (fun p : Fin 0 => (p.elim0 : Expr ζ ℓ d)) = ![] := funext fun p => p.elim0
          have hv : Val.Rep E Γ (.neutral (.ind np 0 #[] #[] #[]) [])
              (.ind ηNat ⟨0, by decide⟩ (fun j => ⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧)
                (fun p => p.elim0) (fun i => i.elim0)) :=
            Val.Rep.neutral (vsp := []) (sp' := [])
              (.ind (s := 0) (fls := #[]) (vps := #[]) (vis := #[]) (rls := Fin.elim0)
                (by decide) hlu rfl (fun j => j.elim0) rfl (fun p => p.elim0) rfl (fun i => i.elim0))
              rfl (fun _ hi => absurd hi (by simp))
          simpa [Expr.nat, hlv, h0] using hv
        exact hfoldSpine hst hrep (Expr.natLit_typed (E := E) (Γ := Γ) ηNat num) hfold
      | @strLit spStr str ηNat ηList ηChar ηOfNat ηOfList hN hL hC hON hOL =>
        cases hsp : ka.strPos? with
        | none => rw [hsp] at hth; exact absurd hth storeM_fail_ne_some
        | some sa =>
          rw [hsp] at hth; dsimp only at hth
          split at hth; swap; · exact absurd hth storeM_fail_ne_some
          rename_i hposEq
          simp only [beq_iff_eq] at hposEq
          obtain ⟨ηNat', ηList', ηChar', ηOfNat', ηOfList', strTy, strLv,
              hN', hL', hC', hON', hOL', hStrTyDen, hstrTy', htyStr⟩ :=
            strLit_typed_of_valid (Γ := Γ) (hka.str sa hsp) str
          rw [hposEq] at hN' hL' hC' hON' hOL'
          cases Option.some.inj (hN.symm.trans hN')
          cases Option.some.inj (hL.symm.trans hL')
          cases Option.some.inj (hC.symm.trans hC')
          cases Option.some.inj (hON.symm.trans hON')
          cases Option.some.inj (hOL.symm.trans hOL')
          have hs₁ := ih.eval_inv hst hth
          obtain ⟨rT, hrT, hdefT⟩ := ih.eval hst hΓ hStrTyDen (EnvRep.of_nil (rls := Fin.elim0) rfl (fun j => j.elim0)) hth
          exact hfoldSpine hs₁ hrT ((TypeEq.ofDefEq (hdefT _ hstrTy')).conv htyStr) hfold
      | @proj pu p s ι η ηU hs c hi lsP vP psP fieldIdxNat fieldIdx vmaj maj' hluU hlu hfi hOK hdmaj =>
        obtain ⟨tmaj, s₁, htmaj, hth⟩ := storeM_bind_eq_some hth
        obtain ⟨wtmaj, s₂, hwtmaj, hth⟩ := storeM_bind_eq_some hth
        have hs₁ := ih.inferVal_inv hst htmaj
        have hs₂ := ih.whnf_inv hs₁ hwtmaj
        have hB := hE.inductiveWF η
        have ⟨ps₁, _, _, is₁, _, _, hps₁, _, _, _, hmaj₁, _, _⟩ := Defeq.recr_inv hheadTy0
        have hpsu : ∀ q, E[Γ] ⊢ psP q : (E.get η).block.paramType lsP psP q := fun q => hB.paramType_conv q hps₁
        have his₁ : is₁ = hi.elim := funext hi.elim
        rw [Inductive.sortType_inl, his₁] at hmaj₁
        have hmajTy : E[Γ] ⊢ maj' : .ind η ⟨s, hs⟩ lsP psP hi.elim :=
          (TypeEq.ofDefEq (Defeq.indDF hps₁ hi.elim)).conv hmaj₁.right
        obtain ⟨Tm, hTmRep, hmajTm⟩ := ih.inferVal hst hΓ hdmaj ⟨_, hmajTy⟩ htmaj
        obtain ⟨rTm, hrTm, hdefTm⟩ := ih.whnf hs₁ hΓ hTmRep ⟨_, hmajTm.regular.choose_spec⟩ hwtmaj
        cases wtmaj with
        | neutral vhM spM =>
          cases vhM with
          | ind p' s' flsM vpsM visM =>
            cases spM with
            | cons _ _ => exact absurd hth storeM_fail_ne_some
            | nil =>
              dsimp only at hth
              obtain ⟨hcond, hth'⟩ := storeM_guard_bind_eq_some hth
              simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff_size_eq_zero] at hcond
              obtain ⟨⟨hpEq, hsEq⟩, hvis0⟩ := hcond
              subst p'; subst s'
              cases hkI : kE[p]? with
              | none => rw [hkI] at hth'; exact absurd hth' storeM_fail_ne_some
              | some ent =>
                rw [hkI] at hth'
                cases ent with
                | «inductive» kI =>
                  dsimp only at hth'
                  obtain ⟨ι', η', hlu', hden⟩ := hkE.getInd hkI
                  cases Option.some.inj (hlu.symm.trans hlu')
                  have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs
                  rw [Array.getElem?_eq_getElem hs_lt] at hth'; dsimp only at hth'
                  obtain ⟨hcs1, hth'⟩ := storeM_guard_bind_eq_some hth'
                  simp only [beq_iff_eq] at hcs1
                  have hc0 : c.val = 0 := by
                    have hsz : ι.nctors ⟨s, hs⟩ = 1 := by rw [← hden.ctorsRow ⟨s, hs⟩]; exact hcs1
                    have := c.isLt; omega
                  cases hmb : kProjMotiveBody pu p s kI (kI.ctors[s]'hs_lt)[0]! flsM fieldIdxNat with
                  | none => rw [hmb] at hth'; exact absurd hth' storeM_fail_ne_some
                  | some mb =>
                    rw [hmb] at hth'; dsimp only at hth'
                    cases hrTm with | @neutral _ _ _ spI hhdI hlenI _ =>
                    cases spI with | cons _ _ => simp at hlenI | nil =>
                    cases hhdI with | @ind _ _ _ _ _ _ _ rlsI psI hsI isI hluI hlsI hdlsI hpsI hdpsI hisI _ =>
                    cases Option.some.inj (hlu.symm.trans hluI)
                    have hT_eq : E[Γ] ⊢ .ind η ⟨s, hs⟩ lsP psP hi.elim ≡
                        .ind η ⟨s, hs⟩ (fun j => ⟦rlsI j⟧) psI isI typ :=
                      (Defeq.uniqTy hE hΓ hmajTy hmajTm).trans
                        (.ofDefEq (hdefTm _ hmajTm.regular.choose_spec))
                    have ⟨hlevEq, hpsEq, _⟩ := Defeq.ind_inj hE hΓ (typeEq_sort_left hE hΓ hT_eq (.indDF hpsu hi.elim))
                    subst hlevEq
                    have hkcEq : (kI.ctors[s]'hs_lt)[0]! = (kI.ctors[s]'hs_lt)[c.val]'((hden.ctorsRow ⟨s, hs⟩).symm ▸ c.isLt) := by
                      have h0lt : 0 < (kI.ctors[s]'hs_lt).size := by omega
                      simp [h0lt, hc0]
                    have hmbDen := kProjMotiveBody_denotes (hi := hi) hluU hlu hden hkcEq hlsI hdlsI
                      (hfi ▸ hmb) (by cases fieldIdx <;> exact hOK.earlier)
                    have hρmb : EnvRep E Γ (VEnv.mk (FLevel.params ℓ) (vmaj :: vpsM.toList.reverse))
                        (fun j => .param j) (Subst.extend psI maj') :=
                      (EnvRep.of_array (by simp [FLevel.params]) (fun j => FLevel.denotes_params j)
                        hpsI hdpsI).push hdmaj
                    have hs₃ := ih.eval_inv hs₂ hth'
                    obtain ⟨R, hRrep, hdefR⟩ := ih.eval hs₂ hΓ hmbDen hρmb hth'
                    have hpsP_I : ∀ q, E[Γ] ⊢ psP q ≡ psI q : (E.get η).block.paramType (fun j => ⟦rlsI j⟧) psP q :=
                      fun q => Defeq.retype hE hΓ (hpsEq q).choose_spec (hpsu q)
                    have hpsI_ty : ∀ q, E[Γ] ⊢ psI q : (E.get η).block.paramType (fun j => ⟦rlsI j⟧) psI q :=
                      fun q => hB.paramType_conv q hpsP_I
                    have hmajTyI : E[Γ] ⊢ maj' : .ind η ⟨s, hs⟩ (fun j => ⟦rlsI j⟧) psI hi.elim := by
                      have hisI : isI = hi.elim := funext hi.elim
                      exact (hisI ▸ hT_eq).conv hmajTy
                    have hprojTyI := hOK.hasType hE hpsI_ty hmajTyI
                    have hprojCongr := hOK.congr hE hpsP_I hmajTy
                    have hprojTyP := (Defeq.retype hE hΓ hprojCongr.symm hprojTyI).right
                    have hmbInst : ((canonicalProjMotive E η ηU ⟨s, hs⟩ c hi (fun j => ⟦rlsI j⟧) Subst.id fieldIdx).instL
                        fun j => (⟦RawLevel.param j⟧ : Level ℓ)).subst (Subst.extend psI maj') =
                        (canonicalProjMotive E η ηU ⟨s, hs⟩ c hi (fun j => ⟦rlsI j⟧) psI fieldIdx).inst maj' := by
                      have hlp : (fun j : Param ℓ => (⟦RawLevel.param j⟧ : Level ℓ)) = (Level.param : Param ℓ → Level ℓ) := rfl
                      rw [hlp]
                      change Expr.subst (Subst.extend psI maj')
                        ((canonicalProjMotive E η ηU ⟨s, hs⟩ c hi (fun j => ⟦rlsI j⟧) Subst.id fieldIdx){(Level.param : Param ℓ → Level ℓ)}) = _
                      rw [Expr.instL_param, ← Expr.inst_subst_lift, canonicalProjMotive_subst]; rfl
                    have ⟨_, hRsort⟩ := hprojTyP.regular
                    have hdefR' := hdefR _ (by rw [hmbInst]; exact hRsort)
                    rw [hmbInst] at hdefR'
                    exact hfoldSpine hs₃ hRrep ((TypeEq.ofDefEq hdefR').conv hprojTyP) hfold
                | _ => exact absurd hth' storeM_fail_ne_some
          | _ => exact absurd hth storeM_fail_ne_some
        | _ => exact absurd hth storeM_fail_ne_some

/-! ### Step 5: `inferOnly_step` -/

private theorem inferOnly_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (ih : FuelSound kE ka E ℓ fuel) :
    ∀ {d : Nat} {e : KExpr} {ρ : VEnv} {vt : Val} {st st' : Store},
      StoreInv E ℓ st →
      inferOnlyM kE ka ℓ (fuel + 1) d e ρ st = some (vt, st') →
      InferOnlyPost E ℓ d e ρ vt ∧ StoreInv E ℓ st' := by
  intro d e ρ vt st st' hst hinf
  unfold inferOnlyM at hinf
  refine withCache_sound hst (fun s vt₀ hs h => hs.2.2.2.1 d e ρ vt₀ h)
    (fun s vt₀ hs hp => hs.insertInferOnly hp) ?_ ?_ hinf
  · refine (?_ : StorePres (StoreInv E ℓ) _).pres; cases e <;> store_pres ih
  · intro vt₀ s' hinf ℓ₀ k Γ ls σ e' T0 hΓ hden hρ hT0
    change E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T0 at hT0
    change ∃ T' : Expr ζ ℓ d, Val.Rep E Γ vt₀ T' ∧ E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T'
    cases hρ with | @mk flsρ vsρ _ _ _ _ hρls hdρls hρvs hdρvs =>
    have hρ' := EnvRep.mk hρls hdρls hρvs hdρvs
    cases hden with
    | @bvar _ idx hlt =>
      obtain ⟨v, hv, hinf⟩ := storeM_ofOption_bind_eq_some hinf
      simp only [VEnv.values] at hv
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hv; subst hv
      simp only [Expr.instL, Expr.subst] at hT0 ⊢
      exact ih.inferVal hst hΓ (hdρvs idx hlt) ⟨T0, hT0⟩ hinf
    | @sort _ fl rl hl =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      simp only [Expr.instL, Expr.subst, level_inst_mk]
      exact ⟨.sort ⟦.succ (rl.inst ls)⟧, .sort (.succ (hl.inst hρls hdρls)), Defeq.sortDF⟩
    | @lam _ kd kb d' b' hdd hdb =>
      obtain ⟨vd, s₁, hev, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      simp only [Expr.instL, Expr.subst] at hT0 ⊢
      have ⟨B, hbody, hπ⟩ := Defeq.lam_inv hT0 hΓ
      have ⟨_, hπTy⟩ := hπ.right
      have ⟨⟨_, hdom⟩, ⟨_, hB⟩⟩ := hπTy.forallE_inv
      obtain ⟨D, hD, hdefD⟩ := ih.eval hst hΓ hdd hρ' hev
      have hD_eq := hdefD _ hdom
      have hbody' := Defeq.snocConv hD_eq hbody
      exact ⟨.forallE D B, .lamType hD hρ' hdb hbody',
        (TypeEq.forallE_dom_congr hE hΓ (.ofDefEq hD_eq) ⟨_, hB⟩).conv (.lamDF hdom hB hB hbody hbody)⟩
    | @forallE _ kd kb d' b' hdd hdb =>
      obtain ⟨td, s₁, htd, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨wu, s₂, hwu, hinf⟩ := storeM_bind_eq_some hinf
      cases wu with | sort u => _ | _ => exact (storeM_fail_ne_some hinf).elim
      obtain ⟨vd, s₃, hvd, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨tb, s₄, htb, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨ww, s₅, hww, hinf⟩ := storeM_bind_eq_some hinf
      cases ww with | sort w => _ | _ => exact (storeM_fail_ne_some hinf).elim
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      have hs₁ := ih.inferOnly_inv hst htd
      have hs₂ := ih.whnf_inv hs₁ hwu
      have hs₃ := ih.eval_inv hs₂ hvd
      have hs₄ := ih.inferOnly_inv hs₃ htb
      simp only [Expr.instL, Expr.subst] at hT0 ⊢
      have ⟨_, _, hdom₀, hcod₀, _⟩ := Defeq.forallE_ty_inv hT0
      obtain ⟨Td, hTd, hdomTd⟩ := ih.inferOnly hst hΓ hdd hρ' ⟨_, hdom₀⟩ htd
      have ⟨_, hTdReg⟩ := hdomTd.regular
      obtain ⟨ru, hru, hdefu⟩ := ih.whnf hs₁ hΓ hTd ⟨_, hTdReg⟩ hwu
      cases hru with | sort hlu =>
      have hdom_u : E[Γ] ⊢ _ : .sort ⟦_⟧ := (TypeEq.ofDefEq (hdefu _ hTdReg)).conv hdomTd
      obtain ⟨D, hD, hdefD⟩ := ih.eval hs₂ hΓ hdd hρ' hvd
      have hD_eq := hdefD _ hdom_u
      have hΓ' : E[Γ.snoc D] ⊢ ok := hΓ.snoc ⟨_, hD_eq.right⟩
      have hcod_D := Defeq.snocConv hD_eq hcod₀
      obtain ⟨Tb, hTb, hcodTb⟩ := ih.inferOnly hs₃ hΓ' hdb (EnvRep.push_fresh hρ' hD hD_eq.right) ⟨_, hcod_D⟩ htb
      have ⟨_, hTbReg⟩ := hcodTb.regular
      obtain ⟨rw_, hrw, hdefw⟩ := ih.whnf hs₄ hΓ' hTb ⟨_, hTbReg⟩ hww
      cases hrw with | sort hlw =>
      have hcod_w : E[Γ.snoc D] ⊢ _ : .sort ⟦_⟧ := (TypeEq.ofDefEq (hdefw _ hTbReg)).conv hcodTb
      have hcod_orig := Defeq.snocConv hD_eq.symm hcod_w
      exact ⟨.sort ⟦.imax _ _⟧, .sort (.imax hlu hlw), Defeq.forallEDF hdom_u hcod_orig hcod_orig⟩
    | @letE _ kt kv kb t' v' b' hdt hdv hdb =>
      obtain ⟨vv, s₁, hv, hinf⟩ := storeM_bind_eq_some hinf
      have hs₁ := ih.eval_inv hst hv
      simp only [Expr.instL, Expr.subst] at hT0 ⊢
      have hzeta := WHRed.zeta_defeq hE hΓ hT0
      have ⟨_, _, hvalt, _, _⟩ := Defeq.letE_inv hT0 hΓ
      obtain ⟨rv, hrv, hdefv⟩ := ih.eval hst hΓ hdv hρ' hv
      have heqv := hdefv _ hvalt
      have hinst_ty : E[Γ] ⊢ (b'.instL fun j => ⟦ls j⟧).subst (σ.extend ((v'.instL fun j => ⟦ls j⟧).subst σ)) : T0 := by
        rw [← Expr.inst_subst_lift]; exact hzeta.right
      have hsub : E[Γ] ⊢ (b'.instL fun j => ⟦ls j⟧).subst (σ.extend ((v'.instL fun j => ⟦ls j⟧).subst σ)) ≡
          (b'.instL fun j => ⟦ls j⟧).subst (σ.extend rv) : T0 :=
        Defeq.subst_congr_or_eq hE hΓ (fun w => by
          cases w using Fin.lastCases with
          | last => exact .inr ⟨_, by simpa using heqv⟩
          | cast u => exact .inl (by simp)) hinst_ty
      obtain ⟨T, hT, hbodyTy⟩ := ih.inferOnly hs₁ hΓ hdb (hρ'.push hrv) ⟨T0, hsub.right⟩ hinf
      have hTT0 : E[Γ] ⊢ T0 ≡ T typ := Defeq.uniqTy hE hΓ hsub.right hbodyTy
      exact ⟨T, hT, hTT0.conv hT0⟩
    | @app _ kf ka f' a' hdf hda =>
      obtain ⟨tf, s₁, htf, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨va, s₂, hva, hinf⟩ := storeM_bind_eq_some hinf
      have hs₁ := ih.inferOnly_inv hst htf
      have hs₂ := ih.eval_inv hs₁ hva
      simp only [Expr.instL, Expr.subst] at hT0 ⊢
      have ⟨_, _, hft, hat, hT_inv⟩ := Defeq.app_inv hT0
      obtain ⟨Tf, hTf, hfTy⟩ := ih.inferOnly hst hΓ hdf hρ' ⟨_, hft⟩ htf
      obtain ⟨ra, hra, hdefa⟩ := ih.eval hs₁ hΓ hda hρ' hva
      have ha_eq := hdefa _ hat
      have ⟨_, hπ⟩ := hft.regular
      have ⟨⟨_, ht₁⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
      have happ_eq : E[Γ] ⊢ .app _ _ ≡ .app _ ra : T0 :=
        hT_inv.symm.conv (.appDF ht₁ ht' hft ha_eq (ht'.inst_congr ha_eq))
      obtain ⟨_, T, hT, happRa⟩ := infer_app_type hE ih hs₂ hΓ hTf hra hfTy ⟨T0, happ_eq.right⟩ hinf
      exact ⟨T, hT, (Defeq.uniqTy hE hΓ happ_eq.right happRa).conv hT0⟩
    | @const _ pos nlevels kind η fls rls hlu hsz hdls =>
      obtain ⟨p, hgc, hinf⟩ := storeM_ofOption_bind_eq_some hinf
      cases p with | mk nl' ty' =>
      obtain ⟨kind', η', hlu', htyDen⟩ := hkE.getConst hgc
      have hpair := Option.some.inj (hlu'.symm.trans hlu)
      cases hpair
      obtain ⟨T, hT, hdefT⟩ := ih.eval hst hΓ htyDen
        (EnvRep.of_nil (by simp [hsz]) (envRep_inst_levels hsz hdls hρls hdρls)) hinf
      simp only [Expr.instL, Expr.subst, level_mk_inst_fn]
      have ⟨u, hu⟩ := (hE.constEntryWF η).constType (Γ := Γ) (fun j => ⟦(rls j).inst ls⟧)
      have hsub := Expr.subst_closed ((E.get η).constType.instL fun j => ⟦(rls j).inst ls⟧) (Fin.elim0 : Subst ζ ℓ 0 d)
      have hdefT' := hdefT _ (by rw [hsub]; exact hu)
      rw [hsub] at hdefT'
      exact ⟨T, hT, (TypeEq.ofDefEq hdefT').conv (Defeq.constDF hu)⟩
    | @ind _ pos s ι η fls fps fis rls ps' hs is' hlu hls hdls hps hdps his hdis =>
      obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
      simp only [hkI] at hinf
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      obtain ⟨rlI, hrlI, heqI⟩ := hden.level
      simp only [Expr.instL, Expr.subst, level_mk_inst_fn] at hT0 ⊢
      have ⟨ps₁, is₁, hps₁, his₁, _⟩ := Defeq.ind_inv hT0
      have hty : E[Γ] ⊢ .ind η ⟨s, hs⟩ (fun j => ⟦(rls j).inst ls⟧)
          (fun i => ((ps' i).instL fun j => ⟦ls j⟧).subst σ)
          (fun i => ((is' i).instL fun j => ⟦ls j⟧).subst σ) :
          .sort ⟦rlI.inst fun j => (rls j).inst ls⟧ := by
        have hlv : (⟦rlI.inst fun j => (rls j).inst ls⟧ : Level ℓ) =
            (E.get η).block.level{fun j => (⟦(rls j).inst ls⟧ : Level ℓ)} := by
          rw [← heqI]; exact Level.mk_inst (fun j => (rls j).inst ls) rlI
        rw [hlv]
        exact (Defeq.indDF hps₁ his₁).right
      exact ⟨_, .sort (hrlI.inst (by simp [hls]) (envRep_inst_levels hls hdls hρls hdρls)), hty⟩
    | @ctor _ pos s c ι η fls fps ffds frecFds rls ps' hs hc fds' rec'
        hlu hls hdls hps hdps hfds hdfds hrec hdrec =>
      obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
      have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs
      have hc_lt : c < (kI.ctors[s]'hs_lt).size := by rw [hden.ctorsRow ⟨s, hs⟩]; exact hc
      simp only [hkI] at hinf
      obtain ⟨kc, hkc, hinf⟩ := storeM_ofOption_bind_eq_some hinf
      rw [Array.getElem?_eq_getElem hs_lt, Option.bind_some, Array.getElem?_eq_getElem hc_lt, Option.some.injEq] at hkc
      subst hkc
      obtain ⟨vps, s₁, hmp, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨vfds, s₂, hmf, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨vis, s₃, hmi, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      obtain ⟨hvps, hs₁, rps, hrps, hdefps⟩ := eval_array_sound ih hst hΓ hps hdps hρ' hmp
      obtain ⟨hvfds, hs₂, rfds, hrfds, hdeffds⟩ := eval_array_sound ih hs₁ hΓ hfds hdfds hρ' hmf
      have hcden := hden.ctors ⟨s, hs⟩ ⟨c, hc⟩
      have hρf := EnvRep.of_reverse_append (by simp [hls])
        (envRep_inst_levels hls hdls hρls hdρls) hvps hrps hvfds hrfds
      obtain ⟨hvis, _, ris, hris, hdefis⟩ := eval_array_sound ih hs₂ hΓ hcden.targetSize hcden.targetIndices hρf hmi
      simp only [Expr.instL, Expr.subst, level_mk_inst_fn] at hT0 ⊢
      have hB := hE.inductiveWF η
      have ⟨ps₁, fds₁, _, hps₁, hfds₁, _, _, hctor_inv⟩ := Defeq.ctor_inv hT0
      have hps₂ := fun p => (hps₁ p).trans (hdefps p _ (hps₁ p).right)
      have hfds₂ := fun f => (hfds₁ f).trans (hdeffds f _ (hfds₁ f).right)
      have hpsu₂ p := hB.paramType_conv p hps₂
      have hfdsu₂ f := (TypeEq.ofDefEq (hB.ordinaryFieldExpr_congr ⟨s, hs⟩ ⟨c, hc⟩ f hps₂ (fun g _ => hfds₂ g))).conv (hfds₂ f).right
      have htis : ∀ i, E[Γ] ⊢ ((((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndices i).instL (fun j => ⟦(rls j).inst ls⟧)).subst (Fin.append rps rfds) ≡ ris i :
          (E.get η).block.indexType (fun j => ⟦(rls j).inst ls⟧) ⟨s, hs⟩ rps
            (fun k => ((((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndices k).instL (fun j => ⟦(rls j).inst ls⟧)).subst (Fin.append rps rfds)) i := fun i =>
        hdefis i _ (hB.targetIndex_congr ⟨s, hs⟩ ⟨c, hc⟩ i hpsu₂ hfdsu₂).left
      have hteq : E[Γ] ⊢ .ind η ⟨s, hs⟩ (fun j => ⟦(rls j).inst ls⟧) ps₁ (fun i =>
            ((((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndices i).instL (fun j => ⟦(rls j).inst ls⟧)).subst (Fin.append ps₁ fds₁)) ≡
          .ind η ⟨s, hs⟩ (fun j => ⟦(rls j).inst ls⟧) rps ris typ := by
        have h1 := Defeq.indDF hps₂ (fun i => hB.targetIndex_congr ⟨s, hs⟩ ⟨c, hc⟩ i hps₂ hfds₂)
        have h2 := Defeq.indDF hpsu₂ htis
        exact .ofDefEq (h1.trans h2)
      refine ⟨.ind η ⟨s, hs⟩ (fun j => ⟦(rls j).inst ls⟧) rps ris,
        .neutral (sp' := []) (.ind hs hlu (by simp [hls]) (envRep_inst_levels hls hdls hρls hdρls) hvps hrps hvis hris)
          rfl (fun _ hi => absurd hi (by simp)),
        (hctor_inv.trans hteq).conv hT0⟩
    | @recr _ pos sNat ι η s fls fl fps fms fmins fis fmaj rls rl ps' ms' mins' is' maj'
        hlu hs hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj =>
      obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
      subst hs
      have hmi_eq : kI.motiveIdx (IndSig.sortIdxToSum s) = ι.motiveIdx s := hden.motiveIdx_eq s
      have hmi_lt : kI.motiveIdx (IndSig.sortIdxToSum s) < fms.size := by
        rw [hmi_eq, hms]; exact ι.motiveIdx_lt s
      simp only [hkI] at hinf
      obtain ⟨mExpr, hmExpr, hinf⟩ := storeM_ofOption_bind_eq_some hinf
      rw [Array.getElem?_eq_getElem hmi_lt, Option.some.injEq] at hmExpr; subst hmExpr
      obtain ⟨vm, s₁, hvm, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨vis, s₂, hmi, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨vmaj, s₃, hmaj, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨r1, s₄, hr1, hinf⟩ := storeM_bind_eq_some hinf
      have hs₁ := ih.eval_inv hst hvm
      have hmDen : KExpr.Denotes E ℓ₀ k (fms[kI.motiveIdx (IndSig.sortIdxToSum s)]'hmi_lt) (ms' s) := by
        simpa [hmi_eq] using hdms s
      obtain ⟨rm, hrm, hdefm⟩ := ih.eval hst hΓ hmDen hρ' hvm
      obtain ⟨hvis, hs₂, ris, hris, hdefis⟩ := eval_array_sound ih hs₁ hΓ his hdis hρ' hmi
      have hs₃ := ih.eval_inv hs₂ hmaj
      obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.eval hs₂ hΓ hdmaj hρ' hmaj
      obtain ⟨hs₄, e1, he1, hdef1⟩ := array_foldlM_apply_sound hE ih hs₃ hΓ hrm hvis hris hr1
      obtain ⟨r, hr, hdefr⟩ := ih.apply hs₄ hΓ he1 hrmaj hinf
      simp only [Expr.instL, Expr.subst, level_inst_mk] at hT0 ⊢
      have hB := hE.inductiveWF η
      have ⟨ps₁, ms₁, _, is₁, maj₁, _, hps₁, hms₁, _, his₁, hmaj₁, hres, hT_inv⟩ := Defeq.recr_inv hT0
      have hm₂ := (hms₁ s).trans (hdefm _ (hms₁ s).right)
      have his₂ := fun i => (his₁ i).trans (hdefis i _ (his₁ i).right)
      have hmaj₂ := hmaj₁.trans (hdefmaj _ hmaj₁.right)
      have hres₂ := hB.motiveResult_congr s hΓ hps₁ hm₂ his₂ hmaj₂
      have h1 : E[Γ] ⊢ .app (rm.apps ris) rmaj ≡ .app e1 rmaj : .sort ⟦rl.inst ls⟧ :=
        (Frame.app rmaj).plug_defeq hE hΓ (fun h => hdef1 _ h) hres₂.right
      have h2 := h1.trans (hdefr _ h1.right)
      exact ⟨r, hr, (hT_inv.trans ((TypeEq.ofDefEq hres₂).trans (.ofDefEq h2))).conv hT0⟩
    | @quot _ pos η fl rl kα kr α' r' hlu hl hdα hdr =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      simp only [Expr.instL, Expr.subst, level_inst_mk] at hT0 ⊢
      have ⟨hαt, hrt⟩ := Defeq.quot_formation_inv hT0
      exact ⟨.sort ⟦rl.inst ls⟧, .sort (hl.inst hρls hdρls), Defeq.quotDF hαt hrt⟩
    | @quotMk _ pos η fl rl kα kr ka α' r' a' hlu hl hdα hdr hda =>
      obtain ⟨vα, s₁, hα, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨vr, s₂, hr, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      have hs₁ := ih.eval_inv hst hα
      obtain ⟨rα, hrα, hdefα⟩ := ih.eval hst hΓ hdα hρ' hα
      obtain ⟨rr, hrr, hdefr⟩ := ih.eval hs₁ hΓ hdr hρ' hr
      simp only [Expr.instL, Expr.subst, level_inst_mk] at hT0 ⊢
      have ⟨α₁, r₁, _, hα₁, hr₁, _, hT_inv⟩ := Defeq.quotMk_prem hT0
      have hq := Defeq.quotDF (η := η) (hα₁.trans (hdefα _ hα₁.right)) (hr₁.trans (hdefr _ hr₁.right))
      exact ⟨.quot η ⟦rl.inst ls⟧ rα rr,
        .neutral (sp' := []) (.quot hlu (hl.inst hρls hdρls) hrα hrr) rfl (fun _ hi => absurd hi (by simp)),
        (hT_inv.trans (.ofDefEq hq)).conv hT0⟩
    | @quotLift _ pos η fl₁ fl₂ rl₁ rl₂ kα kr kβ kf kh ka α' r' β' f' h' a' hlu hl₁ hl₂ hdα hdr hdβ hdf hdh hda =>
      obtain ⟨rβ, hrβ, hdefβ⟩ := ih.eval hst hΓ hdβ hρ' hinf
      simp only [Expr.instL, Expr.subst, level_inst_mk] at hT0 ⊢
      have ⟨_, _, β₁, _, _, _, _, _, hβ₁, _, _, _, hT_inv⟩ := Defeq.quotLift_prem hT0
      exact ⟨rβ, hrβ, (hT_inv.trans (.ofDefEq (hβ₁.trans (hdefβ _ hβ₁.right)))).conv hT0⟩
    | @quotInd _ pos η fl rl kα kr kβ kf ka α' r' β' f' a' hlu hl hdα hdr hdβ hdf hda =>
      obtain ⟨vβ, s₁, hβ, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨va, s₂, ha, hinf⟩ := storeM_bind_eq_some hinf
      have hs₁ := ih.eval_inv hst hβ
      have hs₂ := ih.eval_inv hs₁ ha
      obtain ⟨rβ, hrβ, hdefβ⟩ := ih.eval hst hΓ hdβ hρ' hβ
      obtain ⟨ra, hra, hdefa⟩ := ih.eval hs₁ hΓ hda hρ' ha
      obtain ⟨r, hr, hdefr⟩ := ih.apply hs₂ hΓ hrβ hra hinf
      simp only [Expr.instL, Expr.subst, level_inst_mk] at hT0 ⊢
      have ⟨_, _, β₁, _, a₁, _, _, hβ₁, _, ha₁, hres, hT_inv⟩ := Defeq.quotInd_prem hT0
      have hβ₂ := hβ₁.trans (hdefβ _ hβ₁.right)
      have ha₂ := ha₁.trans (hdefa _ ha₁.right)
      have ⟨_, hm⟩ := hβ₁.regular
      have ⟨⟨_, hq⟩, ⟨_, hp⟩⟩ := hm.forallE_inv
      have hres₂ : E[Γ] ⊢ .app β₁ a₁ ≡ .app rβ ra : .prop :=
        .appDF hq hp hβ₂ ha₂ (hp.inst_congr ha₂)
      have h1 := hres₂.trans (hdefr _ hres₂.right)
      exact ⟨r, hr, (hT_inv.trans (.ofDefEq h1)).conv hT0⟩
    | @natLit _ np num ηNat hlu =>
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      rw [show Expr.instL (fun j => (⟦ls j⟧ : Level ℓ)) (Expr.natLit ηNat num) = Expr.natLit ηNat num from
        Expr.natLit_instL _ ηNat num, Expr.natLit_subst]
      have hrep : Val.Rep E Γ (.neutral (.ind np 0 #[] #[] #[]) []) (Expr.nat ηNat) := by
        have hlv : (fun j : Fin 0 => (⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧ : Level ℓ)) = ![] :=
          funext fun j => j.elim0
        have h0 : (fun p : Fin 0 => (p.elim0 : Expr ζ ℓ d)) = ![] := funext fun p => p.elim0
        have hv : Val.Rep E Γ (.neutral (.ind np 0 #[] #[] #[]) [])
            (.ind ηNat ⟨0, by decide⟩ (fun j => ⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧)
              (fun p => p.elim0) (fun i => i.elim0)) :=
          Val.Rep.neutral (vsp := []) (sp' := [])
            (.ind (s := 0) (fls := #[]) (vps := #[]) (vis := #[]) (rls := Fin.elim0)
              (by decide) hlu rfl (fun j => j.elim0) rfl (fun p => p.elim0) rfl (fun i => i.elim0))
            rfl (fun _ hi => absurd hi (by simp))
        simpa [Expr.nat, hlv, h0] using hv
      exact ⟨Expr.nat ηNat, hrep, Expr.natLit_typed (E := E) (Γ := Γ) ηNat num⟩
    | @strLit _ spStr str ηNat ηList ηChar ηOfNat ηOfList hN hL hC hON hOL =>
      cases hsp : ka.strPos? with
      | none => rw [hsp] at hinf; exact absurd hinf storeM_fail_ne_some
      | some sa =>
        rw [hsp] at hinf; dsimp only at hinf
        split at hinf; swap; · exact absurd hinf storeM_fail_ne_some
        rename_i hposEq
        simp only [beq_iff_eq] at hposEq
        obtain ⟨ηNat', ηList', ηChar', ηOfNat', ηOfList', strTy, strLv,
            hN', hL', hC', hON', hOL', hStrTyDen, hstrTy', htyStr⟩ :=
          strLit_typed_of_valid (Γ := Γ) (hka.str sa hsp) str
        rw [hposEq] at hN' hL' hC' hON' hOL'
        cases Option.some.inj (hN.symm.trans hN')
        cases Option.some.inj (hL.symm.trans hL')
        cases Option.some.inj (hC.symm.trans hC')
        cases Option.some.inj (hON.symm.trans hON')
        cases Option.some.inj (hOL.symm.trans hOL')
        rw [strLit_instL_subst_eq]
        obtain ⟨rT, hrT, hdefT⟩ := ih.eval hst hΓ hStrTyDen (EnvRep.of_nil (rls := Fin.elim0) rfl (fun j => j.elim0)) hinf
        exact ⟨rT, hrT, (TypeEq.ofDefEq (hdefT _ hstrTy')).conv htyStr⟩
    | @proj _ pu p s ι η ηU hs c hi lsP vP psP fieldIdxNat fieldIdx fe e' hluU hlu hfi hOK hde =>
      obtain ⟨tmaj, s₁, htmaj, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨wtmaj, s₂, hwtmaj, hinf⟩ := storeM_bind_eq_some hinf
      have hs₁ := ih.inferOnly_inv hst htmaj
      have hs₂ := ih.whnf_inv hs₁ hwtmaj
      let ls' : Fin ι.nlevels → Level ℓ := fun j => (lsP j){fun m => (⟦ls m⟧ : Level ℓ)}
      let v' : Level ℓ := vP{fun m => (⟦ls m⟧ : Level ℓ)}
      let ps' : Fin ι.nparams → Expr ζ ℓ d := fun q => ((psP q).instL fun m => ⟦ls m⟧).subst σ
      have hOK' : GenericProjOK E η ηU ⟨s, hs⟩ c hi ls' v' fieldIdx := hOK.instL (fun m => (⟦ls m⟧ : Level ℓ))
      rw [show Expr.instL (fun m => (⟦ls m⟧ : Level ℓ)) (canonicalProjTerm E η ηU ⟨s, hs⟩ c hi lsP vP psP fieldIdx e') =
          canonicalProjTerm E η ηU ⟨s, hs⟩ c hi ls' v' (fun q => (psP q).instL fun m => ⟦ls m⟧) fieldIdx
            (e'.instL fun m => ⟦ls m⟧) from canonicalProjTerm_instL ..,
        canonicalProjTerm_subst] at hT0 ⊢
      have hB := hE.inductiveWF η
      have ⟨ps₁, _, _, is₁, _, _, hps₁, _, _, _, hmaj₁, _, _⟩ := Defeq.recr_inv hT0
      have hpsu : ∀ q, E[Γ] ⊢ ps' q : (E.get η).block.paramType ls' ps' q := fun q => hB.paramType_conv q hps₁
      have his₁ : is₁ = hi.elim := funext hi.elim
      rw [Inductive.sortType_inl, his₁] at hmaj₁
      have hmajTy : E[Γ] ⊢ (e'.instL fun m => ⟦ls m⟧).subst σ : .ind η ⟨s, hs⟩ ls' ps' hi.elim :=
        (TypeEq.ofDefEq (Defeq.indDF hps₁ hi.elim)).conv hmaj₁.right
      obtain ⟨Tm, hTmRep, hmajTm⟩ := ih.inferOnly hst hΓ hde hρ' ⟨_, hmajTy⟩ htmaj
      obtain ⟨rTm, hrTm, hdefTm⟩ := ih.whnf hs₁ hΓ hTmRep ⟨_, hmajTm.regular.choose_spec⟩ hwtmaj
      cases wtmaj with
      | neutral vhM spM =>
        cases vhM with
        | ind p' s' flsM vpsM visM =>
          cases spM with
          | cons _ _ => exact absurd hinf storeM_fail_ne_some
          | nil =>
            dsimp only at hinf
            obtain ⟨hcond, hinf'⟩ := storeM_guard_bind_eq_some hinf
            simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff_size_eq_zero] at hcond
            obtain ⟨⟨hpEq, hsEq⟩, hvis0⟩ := hcond
            subst p'; subst s'
            cases hkI : kE[p]? with
            | none => rw [hkI] at hinf'; exact absurd hinf' storeM_fail_ne_some
            | some ent =>
              rw [hkI] at hinf'
              cases ent with
              | «inductive» kI =>
                dsimp only at hinf'
                obtain ⟨ι', η', hlu', hden⟩ := hkE.getInd hkI
                cases Option.some.inj (hlu.symm.trans hlu')
                have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs
                rw [Array.getElem?_eq_getElem hs_lt] at hinf'; dsimp only at hinf'
                obtain ⟨hcs1, hinf'⟩ := storeM_guard_bind_eq_some hinf'
                simp only [beq_iff_eq] at hcs1
                have hc0 : c.val = 0 := by
                  have hsz : ι.nctors ⟨s, hs⟩ = 1 := by rw [← hden.ctorsRow ⟨s, hs⟩]; exact hcs1
                  have := c.isLt; omega
                cases hmb : kProjMotiveBody pu p s kI (kI.ctors[s]'hs_lt)[0]! flsM fieldIdxNat with
                | none => rw [hmb] at hinf'; exact absurd hinf' storeM_fail_ne_some
                | some mb =>
                  rw [hmb] at hinf'; dsimp only at hinf'
                  obtain ⟨vmaj, s₃, hevMaj, hinf'⟩ := storeM_bind_eq_some hinf'
                  have hs₃ := ih.eval_inv hs₂ hevMaj
                  obtain ⟨rmaj, hrmaj, hdefMaj⟩ := ih.eval hs₂ hΓ hde hρ' hevMaj
                  cases hrTm with | @neutral _ _ _ spI hhdI hlenI _ =>
                  cases spI with | cons _ _ => simp at hlenI | nil =>
                  cases hhdI with | @ind _ _ _ _ _ _ _ rlsI psI hsI isI hluI hlsI hdlsI hpsI hdpsI hisI _ =>
                  cases Option.some.inj (hlu.symm.trans hluI)
                  have hT_eq : E[Γ] ⊢ .ind η ⟨s, hs⟩ ls' ps' hi.elim ≡
                      .ind η ⟨s, hs⟩ (fun j => ⟦rlsI j⟧) psI isI typ :=
                    (Defeq.uniqTy hE hΓ hmajTy hmajTm).trans
                      (.ofDefEq (hdefTm _ hmajTm.regular.choose_spec))
                  have ⟨hlevEq, hpsEq, _⟩ := Defeq.ind_inj hE hΓ (typeEq_sort_left hE hΓ hT_eq (.indDF hpsu hi.elim))
                  clear_value ls'
                  subst hlevEq
                  have hkcEq : (kI.ctors[s]'hs_lt)[0]! = (kI.ctors[s]'hs_lt)[c.val]'((hden.ctorsRow ⟨s, hs⟩).symm ▸ c.isLt) := by
                    have h0lt : 0 < (kI.ctors[s]'hs_lt).size := by omega
                    simp [h0lt, hc0]
                  have hmbDen := kProjMotiveBody_denotes (hi := hi) hluU hlu hden hkcEq hlsI hdlsI
                    (hfi ▸ hmb) (by cases fieldIdx <;> exact hOK'.earlier)
                  have hρmb : EnvRep E Γ (VEnv.mk (FLevel.params ℓ) (vmaj :: vpsM.toList.reverse))
                      (fun j => .param j) (Subst.extend psI rmaj) :=
                    (EnvRep.of_array (by simp [FLevel.params]) (fun j => FLevel.denotes_params j)
                      hpsI hdpsI).push hrmaj
                  obtain ⟨R, hRrep, hdefR⟩ := ih.eval hs₃ hΓ hmbDen hρmb hinf'
                  have hpsP_I : ∀ q, E[Γ] ⊢ ps' q ≡ psI q : (E.get η).block.paramType (fun j => ⟦rlsI j⟧) ps' q :=
                    fun q => Defeq.retype hE hΓ (hpsEq q).choose_spec (hpsu q)
                  have hpsI_ty : ∀ q, E[Γ] ⊢ psI q : (E.get η).block.paramType (fun j => ⟦rlsI j⟧) psI q :=
                    fun q => hB.paramType_conv q hpsP_I
                  have hmajEq := hdefMaj _ hmajTy
                  have hmajTyI : E[Γ] ⊢ rmaj : .ind η ⟨s, hs⟩ (fun j => ⟦rlsI j⟧) psI hi.elim := by
                    have hisI : isI = hi.elim := funext hi.elim
                    exact (hisI ▸ hT_eq).conv hmajEq.right
                  have hprojTyI := hOK'.hasType hE hpsI_ty hmajTyI
                  have hprojCongr := hOK'.congr hE hpsP_I hmajEq
                  have hprojTyP := (Defeq.retype hE hΓ hprojCongr.symm hprojTyI).right
                  have hmbInst : ((canonicalProjMotive E η ηU ⟨s, hs⟩ c hi (fun j => ⟦rlsI j⟧) Subst.id fieldIdx).instL
                      fun j => (⟦RawLevel.param j⟧ : Level ℓ)).subst (Subst.extend psI rmaj) =
                      (canonicalProjMotive E η ηU ⟨s, hs⟩ c hi (fun j => ⟦rlsI j⟧) psI fieldIdx).inst rmaj := by
                    have hlp : (fun j : Param ℓ => (⟦RawLevel.param j⟧ : Level ℓ)) = (Level.param : Param ℓ → Level ℓ) := rfl
                    rw [hlp]
                    change Expr.subst (Subst.extend psI rmaj)
                      ((canonicalProjMotive E η ηU ⟨s, hs⟩ c hi (fun j => ⟦rlsI j⟧) Subst.id fieldIdx){(Level.param : Param ℓ → Level ℓ)}) = _
                    rw [Expr.instL_param, ← Expr.inst_subst_lift, canonicalProjMotive_subst]; rfl
                  have ⟨_, hRsort⟩ := hprojTyP.regular
                  have hdefR' := hdefR _ (by rw [hmbInst]; exact hRsort)
                  rw [hmbInst] at hdefR'
                  exact ⟨R, hRrep, (TypeEq.ofDefEq hdefR').conv hprojTyP⟩
              | _ => exact absurd hinf' storeM_fail_ne_some
        | _ => exact absurd hinf storeM_fail_ne_some
      | _ => exact absurd hinf storeM_fail_ne_some

/-! ### Additional helpers for Steps 6–8 -/

private theorem expr_wkFrom_inst_last {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ (n + 1)) :
    (e.wkFrom n).inst (.var (Fin.last n)) = e := by
  rw [Expr.wkFrom, Expr.inst, Expr.rename_subst]
  have hσ : Subst.precomp ((Subst.id : Subst ζ ℓ (n + 1) (n + 1)).extend (.var (Fin.last n))) (Ren.wkFrom n) =
      (Subst.id : Subst ζ ℓ (n + 1) (n + 1)) := by
    funext v
    cases v using Fin.lastCases with
    | last => simp [Subst.precomp, Ren.wkFrom, Subst.id]
    | cast v => simp [Subst.precomp, Ren.wkFrom, Subst.id, v.isLt]
  rw [hσ, Expr.subst_id]

private theorem envRep_lift_var {ζ : Sigs} {E : Env ζ} {ℓ n ℓ₀ k : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n}
    {D rD : Expr ζ ℓ n} {vd : Val}
    (hρ : EnvRep E Γ ρ ls σ) (hrD : Val.Rep E Γ vd rD)
    (hD : E[Γ] ⊢ D ≡ rD typ) :
    EnvRep E (Γ.snoc D) (ρ.push (.neutral (.var n vd) [])) ls σ.lift := by
  have hx : Val.Rep E (Γ.snoc D) (.neutral (.var n vd) []) (.var (Fin.last n)) :=
    .neutral (sp' := []) (.var (Nat.lt_succ_self n) (hrD.wk D)
      (by
        have hw := TypeEq.wkLE (Nat.le_succ n) (.snoc .nil D) hD
        have hwk : ∀ x : Expr ζ ℓ n, Expr.wkLE (Nat.le_succ n) x = x.wk := fun x => by
          simpa using (Expr.wk_wkLE (Nat.le_refl n) x).symm
        have hlast : (⟨n, Nat.lt_succ_self n⟩ : Var (n + 1)) = Fin.last n := rfl
        rw [hlast, Ctx.get_last]
        simpa [hwk] using hw))
      rfl (fun _ hi => absurd hi (by simp))
  have h1 := (hρ.wk D).push hx
  have heq : Subst.extend (fun v => (σ v).wk) (.var (Fin.last n)) = σ.lift := by
    funext v; cases v using Fin.lastCases <;> simp [Subst.lift]
  rwa [heq] at h1

private theorem envTyped_wk {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
    {σ : Subst ζ ℓ k n} (D : Expr ζ ℓ n) (hσ : EnvTyped E Γ σ) :
    EnvTyped E (Γ.snoc D) (fun v => (σ v).wk) := fun v =>
  let ⟨T, ht⟩ := hσ v; ⟨T.wk, ht.wk D⟩

private theorem envTyped_lift {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
    {σ : Subst ζ ℓ k n} {D : Expr ζ ℓ n} (hΓ' : E[Γ.snoc D] ⊢ ok) (hσ : EnvTyped E Γ σ) :
    EnvTyped E (Γ.snoc D) σ.lift := by
  have hvar : E[Γ.snoc D] ⊢ .var (Fin.last n) : (Γ.snoc D).get (Fin.last n) := hΓ'.var (Fin.last n)
  have h1 := (envTyped_wk D hσ).extend hvar
  have heq : Subst.extend (fun v => (σ v).wk) (.var (Fin.last n)) = σ.lift := by
    funext v; cases v using Fin.lastCases <;> simp [Subst.lift]
  rwa [heq] at h1

private theorem getDefInfo_unfold_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {w vb w' : Val} {r T : Expr ζ ℓ n}
    {pos height : Nat} {fls : Array FLevel} {val : KExpr} {sp : List Val}
    {st s₁ s₂ : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE ka E ℓ fuel)
    (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hr : Val.Rep E Γ w r) (ht : E[Γ] ⊢ r : T)
    (hinfo : getDefInfo kE w = some (pos, fls, val, height, sp))
    (hev : evalM kE ka ℓ fuel val (VEnv.mk fls []) st = some (vb, s₁))
    (hfold : foldrSpineMStore (applyM kE ka ℓ fuel) vb sp s₁ = some (w', s₂)) :
    StoreInv E ℓ s₂ ∧ ∃ r' : Expr ζ ℓ n, Val.Rep E Γ w' r' ∧ E[Γ] ⊢ r ≡ r' : T := by
  cases w with
  | sort _ | lam _ _ _ | pi _ _ _ | lamType _ _ _ => simp [getDefInfo] at hinfo
  | neutral vh vsp =>
    cases vh with
    | const pos' fls' =>
      simp only [getDefInfo] at hinfo
      cases hget : kE[pos']? with
      | none => rw [hget] at hinfo; cases hinfo
      | some entry =>
        rw [hget] at hinfo
        cases entry with
        | «axiom» _ _ | «theorem» _ _ | «opaque» _ _ | «inductive» _ | quot _ => cases hinfo
        | «def» nlevels ty' val' height' =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hinfo
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hinfo
          obtain ⟨η', hlu', _, hvalDen⟩ := hkE.getDef hget
          cases hr with | neutral hhd hlen hsp =>
          cases hhd with | @const _ _ _ _ _ rls hlu hls hdls =>
          have hpair := Option.some.inj (hlu.symm.trans hlu')
          cases hpair
          have hs₁ := ih.eval_inv hst hev
          have hρ : EnvRep E Γ (VEnv.mk fls' []) rls Fin.elim0 :=
            .mk hls hdls rfl (fun _ hi => absurd hi (by omega))
          obtain ⟨rb, hrb, hdefb⟩ := ih.eval hst hΓ hvalDen hρ hev
          obtain ⟨hs₂, r', hr', hdefr'⟩ := foldrSpineM_apply_sound hE ih hs₁ hΓ hrb hlen hsp hfold
          have hwf := hE.constEntryWF η'
          have ⟨_, hct⟩ := hwf.constType (Γ := Γ) (fun j => ⟦rls j⟧)
          have hdv := hwf.defValue (Γ := Γ) (fun j => ⟦rls j⟧)
          have hdelta : E[Γ] ⊢ .const η' (fun j => ⟦rls j⟧) ≡
              ((E.get η').defValue.instL fun j => ⟦rls j⟧).wkClosed :
              ((E.get η').constType.instL fun j => ⟦rls j⟧).wkClosed :=
            Defeq.delta hct hdv
          have hsub : ((E.get η').defValue.instL fun j => ⟦rls j⟧).subst (Fin.elim0 : Subst ζ ℓ 0 n) =
              ((E.get η').defValue.instL fun j => ⟦rls j⟧).wkClosed :=
            Expr.subst_closed (n := n) _ Fin.elim0
          have hhead : E[Γ] ⊢ .const η' (fun j => ⟦rls j⟧) ≡ rb :
              ((E.get η').constType.instL fun j => ⟦rls j⟧).wkClosed :=
            hdelta.trans (hsub ▸ hdefb _ (hsub.symm ▸ hdv))
          have h1 : E[Γ] ⊢ applySpine (.const η' fun j => ⟦rls j⟧) _ ≡ applySpine rb _ : T :=
            applySpine_head_defeq hE hΓ (fun h => Defeq.retype hE hΓ hhead h) ht
          exact ⟨hs₂, r', hr', h1.trans (hdefr' T h1.right)⟩
    | _ => simp [getDefInfo] at hinfo

/-! ### Step 6: `conv_step` -/

private theorem getDefInfo_eq_some {kE : KEnv} {w : Val} {pos h : Nat} {fls : Array FLevel}
    {val : KExpr} {sp : List Val}
    (hinfo : getDefInfo kE w = some (pos, fls, val, h, sp)) :
    w = .neutral (.const pos fls) sp ∧ ∃ nl ty, kE[pos]? = some (.def nl ty val h) := by
  cases w with
  | neutral vh vsp =>
    cases vh with
    | const p fs =>
      simp only [getDefInfo] at hinfo
      cases hg : kE[p]? with
      | none => simp [hg] at hinfo
      | some ent =>
        cases ent with
        | «def» nl ty v ht =>
          simp only [hg, Option.some.injEq, Prod.mk.injEq] at hinfo
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hinfo
          exact ⟨rfl, nl, ty, hg⟩
        | _ => simp [hg] at hinfo
    | _ => simp [getDefInfo] at hinfo
  | _ => simp [getDefInfo] at hinfo

set_option maxHeartbeats 800000 in
-- `conv_step` handles all Val×Val conversion branches (sort, pi, lam, eta, proof-irrel, structure-eta, delta, head congruence) in one mutual step
private theorem conv_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE ka E ℓ fuel) :
    ∀ {d : Nat} {v₁ v₂ : Val} {res : Bool} {st st' : Store},
      StoreInv E ℓ st →
      convM kE ka ℓ (fuel + 1) d v₁ v₂ st = (res, st') →
      StoreInv E ℓ st' ∧ (res = true → ConvPost E ℓ d v₁ v₂) := by
  intro n v₁ v₂ res st st' hst hconv
  unfold convM at hconv
  refine withConvCache_sound hE hst
    (fun heq => by
      subst heq
      intro Γ e₁ e₂ T₁ T₂ hΓ hr₁ hr₂ ht₁ ht₂
      exact Val.Rep.coherent hE hΓ hr₁ hr₂ ht₁ ht₂)
    ?_ ?_ hconv
  · -- Goal 1: `StoreInv` preservation on the core conversion body
    intro b s_in s' hs_in h
    have hpi_pres : ∀ w₁ w₂, ConvPres (StoreInv E ℓ)
        (convProofIrrelM ℓ (inferValM kE ka ℓ fuel n) (whnfM kE ka ℓ fuel true n) (convM kE ka ℓ fuel n) w₁ w₂) :=
      fun w₁ w₂ => convProofIrrelM_pres (ih.inferVal_pres n) (ih.whnf_pres true n) (ih.conv_pres n) w₁ w₂
    have hwild_pres : ∀ w₁ w₂, ConvPres (StoreInv E ℓ)
        (convWildcardM kE ℓ (evalM kE ka ℓ fuel) (applyM kE ka ℓ fuel) (whnfM kE ka ℓ fuel true n)
          (inferValM kE ka ℓ fuel n) (convM kE ka ℓ fuel n) w₁ w₂) :=
      fun w₁ w₂ => convWildcardM_pres ih.eval_pres ih.apply_pres (ih.whnf_pres true n)
        (ih.inferVal_pres n) (ih.conv_pres n) w₁ w₂
    have hpair_body : ∀ (f₁ f₂ : StoreM Val) (s0 : Store), StoreInv E ℓ s0 →
        StorePres (StoreInv E ℓ) f₁ → StorePres (StoreInv E ℓ) f₂ →
        (match f₁ s0 with
          | none => (false, s0)
          | some (vb₁, s1) => match f₂ s1 with
            | none => (false, s1)
            | some (vb₂, s2) => convM kE ka ℓ fuel (n + 1) vb₁ vb₂ s2) = (b, s') →
        StoreInv E ℓ s' := by
      intro f₁ f₂ s0 hs0 hf₁ hf₂ hm
      cases h1 : f₁ s0 with
      | none => rw [h1] at hm; cases hm; exact hs0
      | some p1 =>
        rw [h1] at hm; dsimp only at hm
        have hs1 := hf₁.pres p1.1 s0 p1.2 hs0 h1
        cases h2 : f₂ p1.2 with
        | none => rw [h2] at hm; cases hm; exact hs1
        | some p2 =>
          rw [h2] at hm; dsimp only at hm
          exact ih.conv_inv (hf₂.pres p2.1 p1.2 p2.2 hs1 h2) hm
    have hdom_body : ∀ (vd₁ vd₂ : Val) (f₁ f₂ : StoreM Val) (s0 : Store), StoreInv E ℓ s0 →
        StorePres (StoreInv E ℓ) f₁ → StorePres (StoreInv E ℓ) f₂ →
        (let (domOk, s1) := convM kE ka ℓ fuel n vd₁ vd₂ s0
         if domOk then
           match f₁ s1 with
           | none => (false, s1)
           | some (vb₁, s2) => match f₂ s2 with
             | none => (false, s2)
             | some (vb₂, s3) => convM kE ka ℓ fuel (n + 1) vb₁ vb₂ s3
         else (false, s1)) = (b, s') → StoreInv E ℓ s' := by
      intro vd₁ vd₂ f₁ f₂ s0 hs0 hf₁ hf₂ hm
      cases hc : convM kE ka ℓ fuel n vd₁ vd₂ s0 with | mk bOk s1 =>
        rw [hc] at hm; dsimp only at hm
        have hs1 := ih.conv_inv hs0 hc
        cases bOk with
        | false => cases hm; exact hs1
        | true => simp only [↓reduceIte] at hm; exact hpair_body f₁ f₂ s1 hs1 hf₁ hf₂ hm
    have hunfold_conv : ∀ (val : KExpr) (fls : Array FLevel) (sp : List Val)
        (f : Val → Store → Bool × Store) (s0 : Store), StoreInv E ℓ s0 →
        (∀ w, ConvPres (StoreInv E ℓ) (f w)) →
        (match evalM kE ka ℓ fuel val (VEnv.mk fls []) s0 with
          | none => (false, s0)
          | some (vb, s1) => match foldrSpineMStore (applyM kE ka ℓ fuel) vb sp s1 with
            | none => (false, s1)
            | some (w', s2) => f w' s2) = (b, s') → StoreInv E ℓ s' := by
      intro val fls sp f s0 hs0 hf hm
      cases h1 : evalM kE ka ℓ fuel val (VEnv.mk fls []) s0 with
      | none => rw [h1] at hm; cases hm; exact hs0
      | some p1 =>
        rw [h1] at hm; dsimp only at hm
        have hs1 := ih.eval_inv hs0 h1
        cases h2 : foldrSpineMStore (applyM kE ka ℓ fuel) p1.1 sp p1.2 with
        | none => rw [h2] at hm; cases hm; exact hs1
        | some p2 =>
          rw [h2] at hm; dsimp only at hm
          exact (hf p2.1).pres b p2.2 s' ((StorePres.foldrSpineMStore ih.apply_pres).pres p2.1 p1.2 p2.2 hs1 h2) hm
    cases hw₁ : whnfM kE ka ℓ fuel false n v₁ s_in with
    | none => rw [hw₁] at h; cases h; exact hs_in
    | some p1 =>
      rw [hw₁] at h; dsimp only at h
      have hs1 := ih.whnf_inv hs_in hw₁
      cases hw₂ : whnfM kE ka ℓ fuel false n v₂ p1.2 with
      | none => rw [hw₂] at h; cases h; exact hs1
      | some p2 =>
        rw [hw₂] at h; dsimp only at h
        have hs2 := ih.whnf_inv hs1 hw₂
        cases heq : (p1.1 == p2.1) with
        | true => rw [heq] at h; simp only [↓reduceIte] at h; cases h; exact hs2
        | false =>
          rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hwild_step : ∀ {w₁ w₂ : Val},
              (let (piOk, st3) := convProofIrrelM ℓ (inferValM kE ka ℓ fuel n)
                 (whnfM kE ka ℓ fuel true n) (convM kE ka ℓ fuel n) w₁ w₂ p2.2
               if piOk then (true, st3)
               else convWildcardM kE ℓ (evalM kE ka ℓ fuel) (applyM kE ka ℓ fuel)
                 (whnfM kE ka ℓ fuel true n) (inferValM kE ka ℓ fuel n) (convM kE ka ℓ fuel n) w₁ w₂ st3) = (b, s') →
              StoreInv E ℓ s' := by
            intro w₁ w₂ hm
            cases hpi : convProofIrrelM ℓ (inferValM kE ka ℓ fuel n)
                (whnfM kE ka ℓ fuel true n) (convM kE ka ℓ fuel n) w₁ w₂ p2.2 with | mk bOk s3 =>
              rw [hpi] at hm; dsimp only at hm
              have hs3 := (hpi_pres w₁ w₂).pres bOk p2.2 s3 hs2 hpi
              cases bOk with
              | true => cases hm; exact hs3
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at hm; exact (hwild_pres w₁ w₂).pres b s3 s' hs3 hm
          have heta_left_inv : ∀ (d₁ b₁ : KExpr) (ρ₁ : VEnv) (w₂ : Val),
              (let (piOk, st3) := convProofIrrelM ℓ (inferValM kE ka ℓ fuel n)
                 (whnfM kE ka ℓ fuel true n) (convM kE ka ℓ fuel n) (.lam d₁ ρ₁ b₁) w₂ p2.2
               if piOk then (true, st3)
               else match getDefInfo kE w₂ with
                 | some (_, fls₂, val₂, _, sp₂) =>
                   match evalM kE ka ℓ fuel val₂ (VEnv.mk fls₂ []) st3 with
                   | none => (false, st3)
                   | some (vb, st4) => match foldrSpineMStore (applyM kE ka ℓ fuel) vb sp₂ st4 with
                     | none => (false, st4)
                     | some (w₂', st5) => convM kE ka ℓ fuel n (.lam d₁ ρ₁ b₁) w₂' st5
                 | none =>
                   match evalM kE ka ℓ fuel d₁ ρ₁ st3 with
                   | none => (false, st3)
                   | some (vd₁, st4) => match inferValM kE ka ℓ fuel n w₂ st4 with
                     | none => (false, st4)
                     | some (t₂, st5) => match whnfM kE ka ℓ fuel true n t₂ st5 with
                       | some (.pi d₂ ρ₂ _, st6) =>
                         match evalM kE ka ℓ fuel d₂ ρ₂ st6 with
                         | none => (false, st6)
                         | some (vd₂, st7) =>
                           let (domOk, st8) := convM kE ka ℓ fuel n vd₁ vd₂ st7
                           if domOk then
                             let x := Val.neutral (.var n vd₁) []
                             match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st8 with
                             | none => (false, st8)
                             | some (vb₁, st9) => match applyM kE ka ℓ fuel w₂ x st9 with
                               | none => (false, st9)
                               | some (vb₂, st10) => convM kE ka ℓ fuel (n + 1) vb₁ vb₂ st10
                           else (false, st8)
                       | some (.lamType vd₂ _ _, st6) =>
                         let (domOk, st7) := convM kE ka ℓ fuel n vd₁ vd₂ st6
                         if domOk then
                           let x := Val.neutral (.var n vd₁) []
                           match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st7 with
                           | none => (false, st7)
                           | some (vb₁, st8) => match applyM kE ka ℓ fuel w₂ x st8 with
                             | none => (false, st8)
                             | some (vb₂, st9) => convM kE ka ℓ fuel (n + 1) vb₁ vb₂ st9
                         else (false, st7)
                       | some (_, st6) => (false, st6)
                       | none => (false, st5)) = (b, s') → StoreInv E ℓ s' := by
            intro d₁ b₁ ρ₁ w₂ hm
            cases hpi : convProofIrrelM ℓ (inferValM kE ka ℓ fuel n)
                (whnfM kE ka ℓ fuel true n) (convM kE ka ℓ fuel n) (.lam d₁ ρ₁ b₁) w₂ p2.2 with | mk bOk s3 =>
              rw [hpi] at hm; dsimp only at hm
              have hs3 := (hpi_pres (.lam d₁ ρ₁ b₁) w₂).pres bOk p2.2 s3 hs2 hpi
              cases bOk with
              | true => cases hm; exact hs3
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hm
                cases hdef : getDefInfo kE w₂ with
                | some info =>
                  rcases info with ⟨_, fls₂, val₂, _, sp₂⟩
                  rw [hdef] at hm; dsimp only at hm
                  exact hunfold_conv val₂ fls₂ sp₂ (fun w₂' => convM kE ka ℓ fuel n (.lam d₁ ρ₁ b₁) w₂') s3 hs3
                    (fun w₂' => ih.conv_pres n (.lam d₁ ρ₁ b₁) w₂') hm
                | none =>
                  rw [hdef] at hm; dsimp only at hm
                  cases h1 : evalM kE ka ℓ fuel d₁ ρ₁ s3 with
                  | none => rw [h1] at hm; cases hm; exact hs3
                  | some q1 =>
                    rw [h1] at hm; dsimp only at hm
                    have hs4 := ih.eval_inv hs3 h1
                    cases h2 : inferValM kE ka ℓ fuel n w₂ q1.2 with
                    | none => rw [h2] at hm; cases hm; exact hs4
                    | some q2 =>
                      rw [h2] at hm; dsimp only at hm
                      have hs5 := ih.inferVal_inv hs4 h2
                      cases h3 : whnfM kE ka ℓ fuel true n q2.1 q2.2 with
                      | none => rw [h3] at hm; cases hm; exact hs5
                      | some q3 =>
                        rcases q3 with ⟨vq3, sq3⟩
                        rw [h3] at hm
                        have hs6 := ih.whnf_inv hs5 h3
                        cases vq3 with
                        | pi d₂ ρ₂ _ =>
                          dsimp only at hm
                          cases h4 : evalM kE ka ℓ fuel d₂ ρ₂ sq3 with
                          | none => rw [h4] at hm; cases hm; exact hs6
                          | some q4 =>
                            rw [h4] at hm; dsimp only at hm
                            exact hdom_body q1.1 q4.1 _ _ q4.2 (ih.eval_inv hs6 h4)
                              (ih.eval_pres _ _) (ih.apply_pres _ _) hm
                        | lamType vd₂ _ _ =>
                          dsimp only at hm
                          exact hdom_body q1.1 vd₂ _ _ sq3 hs6
                            (ih.eval_pres _ _) (ih.apply_pres _ _) hm
                        | _ => cases hm; exact hs6
          have heta_right_inv : ∀ (w₁ : Val) (d₂ b₂ : KExpr) (ρ₂ : VEnv),
              (let (piOk, st3) := convProofIrrelM ℓ (inferValM kE ka ℓ fuel n)
                 (whnfM kE ka ℓ fuel true n) (convM kE ka ℓ fuel n) w₁ (.lam d₂ ρ₂ b₂) p2.2
               if piOk then (true, st3)
               else match getDefInfo kE w₁ with
                 | some (_, fls₁, val₁, _, sp₁) =>
                   match evalM kE ka ℓ fuel val₁ (VEnv.mk fls₁ []) st3 with
                   | none => (false, st3)
                   | some (vb, st4) => match foldrSpineMStore (applyM kE ka ℓ fuel) vb sp₁ st4 with
                     | none => (false, st4)
                     | some (w₁', st5) => convM kE ka ℓ fuel n w₁' (.lam d₂ ρ₂ b₂) st5
                 | none => convM kE ka ℓ fuel n (.lam d₂ ρ₂ b₂) w₁ st3) = (b, s') → StoreInv E ℓ s' := by
            intro w₁ d₂ b₂ ρ₂ hm
            cases hpi : convProofIrrelM ℓ (inferValM kE ka ℓ fuel n)
                (whnfM kE ka ℓ fuel true n) (convM kE ka ℓ fuel n) w₁ (.lam d₂ ρ₂ b₂) p2.2 with | mk bOk s3 =>
              rw [hpi] at hm; dsimp only at hm
              have hs3 := (hpi_pres w₁ (.lam d₂ ρ₂ b₂)).pres bOk p2.2 s3 hs2 hpi
              cases bOk with
              | true => cases hm; exact hs3
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hm
                cases hdef : getDefInfo kE w₁ with
                | some info =>
                  rcases info with ⟨_, fls₁, val₁, _, sp₁⟩
                  rw [hdef] at hm; dsimp only at hm
                  exact hunfold_conv val₁ fls₁ sp₁ (fun w₁' => convM kE ka ℓ fuel n w₁' (.lam d₂ ρ₂ b₂)) s3 hs3
                    (fun w₁' => ih.conv_pres n w₁' (.lam d₂ ρ₂ b₂)) hm
                | none => rw [hdef] at hm; dsimp only at hm; exact ih.conv_inv hs3 hm
          cases hw₁_c : p1.1 <;> cases hw₂_c : p2.1 <;> rw [hw₁_c, hw₂_c] at h <;> dsimp only at h
          all_goals first
            | (cases h; exact hs2)
            | exact hwild_step h
            | exact heta_left_inv _ _ _ _ h
            | exact heta_right_inv _ _ _ _ h
            | exact hdom_body _ _ _ _ p2.2 hs2 (ih.inferOnly_pres _ _ _) (ih.inferOnly_pres _ _ _) h
            | (cases hpi : convProofIrrelM ℓ (inferValM kE ka ℓ fuel n)
                  (whnfM kE ka ℓ fuel true n) (convM kE ka ℓ fuel n) (.lam _ _ _) (.lam _ _ _) p2.2 with | mk bOk s3 =>
                rw [hpi] at h; dsimp only at h
                have hs3 := (hpi_pres _ _).pres bOk p2.2 s3 hs2 hpi
                cases bOk with
                | true => cases h; exact hs3
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  cases h1 : evalM kE ka ℓ fuel _ _ s3 with
                  | none => rw [h1] at h; cases h; exact hs3
                  | some q1 =>
                    rw [h1] at h; dsimp only at h
                    have hs4 := ih.eval_inv hs3 h1
                    cases h2 : evalM kE ka ℓ fuel _ _ q1.2 with
                    | none => rw [h2] at h; cases h; exact hs4
                    | some q2 =>
                      rw [h2] at h; dsimp only at h
                      exact hdom_body q1.1 q2.1 _ _ q2.2 (ih.eval_inv hs4 h2) (ih.eval_pres _ _) (ih.eval_pres _ _) h)
            | (cases h1 : evalM kE ka ℓ fuel _ _ p2.2 with
                | none => rw [h1] at h; cases h; exact hs2
                | some q1 =>
                  rw [h1] at h; dsimp only at h
                  first
                  | exact hdom_body q1.1 _ _ _ q1.2 (ih.eval_inv hs2 h1) (ih.eval_pres _ _) (ih.inferOnly_pres _ _ _) h
                  | exact hdom_body _ q1.1 _ _ q1.2 (ih.eval_inv hs2 h1) (ih.inferOnly_pres _ _ _) (ih.eval_pres _ _) h
                  | (have hs3 := ih.eval_inv hs2 h1
                     cases h2 : evalM kE ka ℓ fuel _ _ q1.2 with
                     | none => rw [h2] at h; cases h; exact hs3
                     | some q2 =>
                       rw [h2] at h; dsimp only at h
                       exact hdom_body q1.1 q2.1 _ _ q2.2 (ih.eval_inv hs3 h2) (ih.eval_pres _ _) (ih.eval_pres _ _) h))
  · -- Goal 2: semantic `ConvPost` when the core conversion body returns `(true, s')`
    intro s' hconv Γ e₁ e₂ T₁ T₂ hΓ hv₁ hv₂ ht₁ ht₂
    cases hw₁ : whnfM kE ka ℓ fuel false n v₁ st with
    | none => rw [hw₁] at hconv; cases hconv
    | some p1 =>
      rw [hw₁] at hconv; dsimp only at hconv
      obtain ⟨w₁, st1⟩ := p1
      have hs1 := ih.whnf_inv hst hw₁
      cases hw₂ : whnfM kE ka ℓ fuel false n v₂ st1 with
      | none => rw [hw₂] at hconv; cases hconv
      | some p2 =>
        rw [hw₂] at hconv; dsimp only at hconv
        obtain ⟨w₂, st2⟩ := p2
        have hs2 := ih.whnf_inv hs1 hw₂
        obtain ⟨r₁, hr₁, hdef₁⟩ := ih.whnf hst hΓ hv₁ ⟨T₁, ht₁⟩ hw₁
        obtain ⟨r₂, hr₂, hdef₂⟩ := ih.whnf hs1 hΓ hv₂ ⟨T₂, ht₂⟩ hw₂
        have he₁ : E[Γ] ⊢ e₁ ≡ r₁ : T₁ := hdef₁ T₁ ht₁
        have he₂ : E[Γ] ⊢ e₂ ≡ r₂ : T₂ := hdef₂ T₂ ht₂
        have ht₁' : E[Γ] ⊢ r₁ : T₁ := he₁.right
        have ht₂' : E[Γ] ⊢ r₂ : T₂ := he₂.right
        suffices hr12 : E[Γ] ⊢ r₁ ≡ r₂ : T₁ by
          exact he₁.trans (hr12.trans (Defeq.retype hE hΓ he₂.symm hr12.right))
        by_cases hbeq2 : (w₁ == w₂) = true
        · obtain rfl := Val.eq_of_beq hbeq2
          exact Val.Rep.coherent hE hΓ hr₁ hr₂ ht₁' ht₂'
        · simp only [Bool.not_eq_true] at hbeq2
          simp only [hbeq2, Bool.false_eq_true, ↓reduceIte] at hconv
          -- Proof irrelevance helper (used in `.lam`/`.lam`, `.lam`/w₂, w₁/`.lam`, and wildcard)
          have hpi : ∀ {s0 sA : Store}, StoreInv E ℓ s0 →
              convProofIrrelM ℓ (inferValM kE ka ℓ fuel n) (whnfM kE ka ℓ fuel true n)
                (convM kE ka ℓ fuel n) w₁ w₂ s0 = (true, sA) →
              E[Γ] ⊢ r₁ ≡ r₂ : T₁ := by
            intro s0 sA hs0 h
            unfold convProofIrrelM at h
            cases hi₁ : inferValM kE ka ℓ fuel n w₁ s0 with
            | none => rw [hi₁] at h; cases h
            | some q1 =>
              rw [hi₁] at h; dsimp only at h
              obtain ⟨t₁, stA⟩ := q1
              have hsA := ih.inferVal_inv hs0 hi₁
              cases hi₁s : inferValM kE ka ℓ fuel n t₁ stA with
              | none => rw [hi₁s] at h; cases h
              | some q2 =>
                rw [hi₁s] at h; dsimp only at h
                obtain ⟨s₁, stB⟩ := q2
                have hsB := ih.inferVal_inv hsA hi₁s
                cases hws : whnfM kE ka ℓ fuel true n s₁ stB with
                | none => rw [hws] at h; cases h
                | some q3 =>
                  rw [hws] at h; dsimp only at h
                  obtain ⟨ws, stC⟩ := q3
                  have hsC := ih.whnf_inv hsB hws
                  cases ws with
                  | sort u₁ =>
                    by_cases huz : kLevelEq ℓ u₁ .zero = true
                    · simp only [huz, ↓reduceIte] at h
                      cases hi₂ : inferValM kE ka ℓ fuel n w₂ stC with
                      | none => rw [hi₂] at h; cases h
                      | some q4 =>
                        rw [hi₂] at h; dsimp only at h
                        obtain ⟨t₂, stD⟩ := q4
                        have hsD := ih.inferVal_inv hsC hi₂
                        obtain ⟨T₁', ht₁'_rep, hr₁_T₁'⟩ := ih.inferVal hs0 hΓ hr₁ ⟨T₁, ht₁'⟩ hi₁
                        obtain ⟨S₁, hs₁_rep, hT₁'_S₁⟩ := ih.inferVal hsA hΓ ht₁'_rep ⟨_, hr₁_T₁'.regular.choose_spec⟩ hi₁s
                        obtain ⟨rS₁, hrS₁, hdefS₁⟩ := ih.whnf hsB hΓ hs₁_rep ⟨_, hT₁'_S₁.regular.choose_spec⟩ hws
                        cases hrS₁ with | @sort _ ru₁ hu₁ =>
                        have hu0 : (⟦ru₁⟧ : Level ℓ) = Level.zero := kLevelEq_sound huz hu₁ .zero
                        have ⟨_, hS₁_sort⟩ := hT₁'_S₁.regular
                        have hS₁_eq := hdefS₁ _ hS₁_sort
                        rw [hu0] at hS₁_eq
                        have hT₁'_prop : E[Γ] ⊢ T₁' : .prop := (TypeEq.ofDefEq hS₁_eq).conv hT₁'_S₁
                        obtain ⟨T₂', ht₂'_rep, hr₂_T₂'⟩ := ih.inferVal hsC hΓ hr₂ ⟨T₂, ht₂'⟩ hi₂
                        have ⟨_, hT₂'_sort⟩ := hr₂_T₂'.regular
                        have hT₁₂ := ih.conv hsD hΓ ht₁'_rep ht₂'_rep hT₁'_prop hT₂'_sort h
                        have hr₂_T₁' : E[Γ] ⊢ r₂ : T₁' := (TypeEq.ofDefEq hT₁₂.symm).conv hr₂_T₂'
                        exact Defeq.retype hE hΓ (Defeq.proofIrrel hT₁'_prop hr₁_T₁' hr₂_T₁') ht₁'
                    · simp only [Bool.not_eq_true] at huz; simp [huz] at h
                  | _ => simp at h
          -- Helper for Π / lamType combinations
          have hpi_comb : ∀ {D₁ D₂ : Expr ζ ℓ n} {B₁ B₂ : Expr ζ ℓ (n + 1)}
              {vd₁ vd₂ : Val} {rD₁ rD₂ : Expr ζ ℓ n} {u₁ v₁ : Level ℓ}
              (hD₁ : E[Γ] ⊢ D₁ : .sort u₁) (hB₁ : E[Γ.snoc D₁] ⊢ B₁ : .sort v₁)
              (hT₁ : E[Γ] ⊢ T₁ ≡ .sort (u₁.imax v₁) typ)
              (hrD₁ : Val.Rep E Γ vd₁ rD₁) (heD₁ : E[Γ] ⊢ D₁ ≡ rD₁ : .sort u₁)
              (hrD₂ : Val.Rep E Γ vd₂ rD₂) {u₂ v₂ : Level ℓ}
              (hD₂ : E[Γ] ⊢ D₂ : .sort u₂) (hB₂ : E[Γ.snoc D₂] ⊢ B₂ : .sort v₂)
              (heD₂ : E[Γ] ⊢ D₂ ≡ rD₂ : .sort u₂)
              {sD sD' sB sB' : Store}
              (hsD : StoreInv E ℓ sD)
              (hconvD : convM kE ka ℓ fuel n vd₁ vd₂ sD = (true, sD'))
              {vb₁ vb₂ : Val}
              (hb₁_ev : ∀ (hΓ' : E[Γ.snoc D₁] ⊢ ok),
                ∃ rB₁, Val.Rep E (Γ.snoc D₁) vb₁ rB₁ ∧ E[Γ.snoc D₁] ⊢ B₁ ≡ rB₁ : .sort v₁)
              (hb₂_ev : ∀ (hΓ' : E[Γ.snoc D₁] ⊢ ok) (hD₁₂ : E[Γ] ⊢ D₁ ≡ D₂ : .sort u₁),
                ∃ rB₂, Val.Rep E (Γ.snoc D₁) vb₂ rB₂ ∧ E[Γ.snoc D₁] ⊢ B₂ ≡ rB₂ : .sort v₂)
              (hsB : StoreInv E ℓ sB)
              (hconvB : convM kE ka ℓ fuel (n + 1) vb₁ vb₂ sB = (true, sB')),
              E[Γ] ⊢ .forallE D₁ B₁ ≡ .forallE D₂ B₂ : T₁ := by
            intro D₁ D₂ B₁ B₂ vd₁ vd₂ rD₁ rD₂ u₁ v₁ hD₁ hB₁ hT₁ hrD₁ heD₁ hrD₂ u₂ v₂ hD₂ hB₂ heD₂
              sD sD' sB sB' hsD hconvD vb₁ vb₂ hb₁_ev hb₂_ev hsB hconvB
            have hD12' := ih.conv hsD hΓ hrD₁ hrD₂ heD₁.right heD₂.right hconvD
            have hD12 : E[Γ] ⊢ D₁ ≡ D₂ : .sort u₁ :=
              heD₁.trans (hD12'.trans (Defeq.retype hE hΓ heD₂.symm hD12'.right))
            have hΓ' : E[Γ.snoc D₁] ⊢ ok := hΓ.snoc ⟨u₁, hD₁⟩
            obtain ⟨rB₁, hrB₁, heB₁⟩ := hb₁_ev hΓ'
            obtain ⟨rB₂, hrB₂, heB₂⟩ := hb₂_ev hΓ' hD12
            have hB12' := ih.conv hsB hΓ' hrB₁ hrB₂ heB₁.right heB₂.right hconvB
            have hB12 : E[Γ.snoc D₁] ⊢ B₁ ≡ B₂ : .sort v₁ :=
              heB₁.trans (hB12'.trans (Defeq.retype hE hΓ' heB₂.symm hB12'.right))
            exact hT₁.symm.conv (.forallEDF hD12 hB12 (Defeq.snocConv hD12 hB12))
          -- Helper for function η left (`.lam d₁ ρ₁ b₁` vs non-lam `w₂`)
          have heta_left : ∀ {d₁ b₁ : KExpr} {ρ₁ : VEnv}
              (hw₁_eq : w₁ = .lam d₁ ρ₁ b₁),
              (let (piOk, st3) := convProofIrrelM ℓ (inferValM kE ka ℓ fuel n)
                 (whnfM kE ka ℓ fuel true n) (convM kE ka ℓ fuel n) w₁ w₂ st2
               if piOk then (true, st3)
               else
                 match getDefInfo kE w₂ with
                 | some (_, fls₂, val₂, _, sp₂) =>
                   match evalM kE ka ℓ fuel val₂ (VEnv.mk fls₂ []) st3 with
                   | none => (false, st3)
                   | some (vb, st4) =>
                     match foldrSpineMStore (applyM kE ka ℓ fuel) vb sp₂ st4 with
                     | none => (false, st4)
                     | some (w₂', st5) => convM kE ka ℓ fuel n w₁ w₂' st5
                 | none =>
                   match evalM kE ka ℓ fuel d₁ ρ₁ st3 with
                   | none => (false, st3)
                   | some (vd₁, st4) =>
                     match inferValM kE ka ℓ fuel n w₂ st4 with
                     | none => (false, st4)
                     | some (t₂, st5) =>
                       match whnfM kE ka ℓ fuel true n t₂ st5 with
                       | some (.pi d₂ ρ₂ _, st6) =>
                         match evalM kE ka ℓ fuel d₂ ρ₂ st6 with
                         | none => (false, st6)
                         | some (vd₂, st7) =>
                           let (domOk, st8) := convM kE ka ℓ fuel n vd₁ vd₂ st7
                           if domOk then
                             let x := Val.neutral (.var n vd₁) []
                             match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st8 with
                             | none => (false, st8)
                             | some (vb₁, st9) =>
                               match applyM kE ka ℓ fuel w₂ x st9 with
                               | none => (false, st9)
                               | some (vb₂, st10) => convM kE ka ℓ fuel (n + 1) vb₁ vb₂ st10
                           else (false, st8)
                       | some (.lamType vd₂ _ _, st6) =>
                         let (domOk, st7) := convM kE ka ℓ fuel n vd₁ vd₂ st6
                         if domOk then
                           let x := Val.neutral (.var n vd₁) []
                           match evalM kE ka ℓ fuel b₁ (ρ₁.push x) st7 with
                           | none => (false, st7)
                           | some (vb₁, st8) =>
                             match applyM kE ka ℓ fuel w₂ x st8 with
                             | none => (false, st8)
                             | some (vb₂, st9) => convM kE ka ℓ fuel (n + 1) vb₁ vb₂ st9
                         else (false, st7)
                       | some (_, st6) => (false, st6)
                       | none => (false, st5)) = (true, s') →
              E[Γ] ⊢ r₁ ≡ r₂ : T₁ := by
            intro d₁ b₁ ρ₁ hw₁_eq h
            cases hpi_c : convProofIrrelM ℓ (inferValM kE ka ℓ fuel n)
                (whnfM kE ka ℓ fuel true n) (convM kE ka ℓ fuel n) w₁ w₂ st2 with
            | mk piOk st3 =>
              rw [hpi_c] at h; dsimp only at h
              have hs3 := (convProofIrrelM_pres (ih.inferVal_pres n) (ih.whnf_pres true n) (ih.conv_pres n) _ _).pres _ _ _ hs2 hpi_c
              cases piOk with
              | true => exact hpi hs2 hpi_c
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                cases hdef₂_info : getDefInfo kE w₂ with
                | some info₂ =>
                  rcases info₂ with ⟨pos₂, fls₂, val₂, h₂, sp₂⟩
                  rw [hdef₂_info] at h; dsimp only at h
                  cases hev : evalM kE ka ℓ fuel val₂ (VEnv.mk fls₂ []) st3 with
                  | none => rw [hev] at h; cases h
                  | some q1 =>
                    rw [hev] at h; dsimp only at h
                    cases hfold : foldrSpineMStore (applyM kE ka ℓ fuel) q1.1 sp₂ q1.2 with
                    | none => rw [hfold] at h; cases h
                    | some q2 =>
                      rw [hfold] at h; dsimp only at h
                      obtain ⟨hs5, r₂', hr₂', he₂'⟩ :=
                        getDefInfo_unfold_sound hE hkE ih hs3 hΓ hr₂ ht₂' hdef₂_info hev hfold
                      have hc := ih.conv hs5 hΓ hr₁ hr₂' ht₁' he₂'.right h
                      exact hc.trans (Defeq.retype hE hΓ he₂'.symm hc.right)
                | none =>
                  rw [hdef₂_info] at h; dsimp only at h
                  subst hw₁_eq
                  cases hr₁ with | @lam _ _ _ _ _ ls₁ σ₁ d₁' _ hρ₁ hd₁ hb₁ =>
                  let D₁ : Expr ζ ℓ n := (d₁'.instL fun j => ⟦ls₁ j⟧).subst σ₁
                  cases hevd₁ : evalM kE ka ℓ fuel d₁ ρ₁ st3 with
                  | none => rw [hevd₁] at h; cases h
                  | some q1 =>
                    rw [hevd₁] at h; dsimp only at h
                    obtain ⟨vd₁, st4⟩ := q1
                    have hs4 := ih.eval_inv hs3 hevd₁
                    cases hit₂ : inferValM kE ka ℓ fuel n w₂ st4 with
                    | none => rw [hit₂] at h; cases h
                    | some q2 =>
                      rw [hit₂] at h; dsimp only at h
                      obtain ⟨t₂, st5⟩ := q2
                      have hs5 := ih.inferVal_inv hs4 hit₂
                      have ⟨B₁, hbody₁, hT₁⟩ := Defeq.lam_inv ht₁' hΓ
                      have ⟨_, hπ₁⟩ := hT₁.right
                      have ⟨⟨u₁, hD₁⟩, ⟨v₁, hB₁⟩⟩ := hπ₁.forallE_inv
                      obtain ⟨rD₁, hrD₁, hdefD₁⟩ := ih.eval hs3 hΓ hd₁ hρ₁ hevd₁
                      have heD₁ := hdefD₁ _ hD₁
                      obtain ⟨T₂', ht₂'_rep, hr₂_T₂'⟩ := ih.inferVal hs4 hΓ hr₂ ⟨T₂, ht₂'⟩ hit₂
                      cases hwt₂ : whnfM kE ka ℓ fuel true n t₂ st5 with
                      | none => rw [hwt₂] at h; cases h
                      | some q3 =>
                        rw [hwt₂] at h; dsimp only at h
                        obtain ⟨wt₂, st6⟩ := q3
                        have hs6 := ih.whnf_inv hs5 hwt₂
                        obtain ⟨rT₂, hrT₂, hdefT₂⟩ := ih.whnf hs5 hΓ ht₂'_rep ⟨_, hr₂_T₂'.regular.choose_spec⟩ hwt₂
                        have ⟨_, hT₂'_sort⟩ := hr₂_T₂'.regular
                        have hr₂_rT₂ : E[Γ] ⊢ r₂ : rT₂ :=
                          (TypeEq.ofDefEq (hdefT₂ _ hT₂'_sort)).conv hr₂_T₂'
                        have hdom₂_ex : ∃ (D₂ : Expr ζ ℓ n) (B₂ : Expr ζ ℓ (n + 1)) (vd₂ : Val) (rD₂ : Expr ζ ℓ n)
                            (u₂ v₂ : Level ℓ) (sA sB sC sD : Store),
                            rT₂ = .forallE D₂ B₂ ∧ E[Γ] ⊢ D₂ : .sort u₂ ∧ E[Γ.snoc D₂] ⊢ B₂ : .sort v₂ ∧
                            Val.Rep E Γ vd₂ rD₂ ∧ E[Γ] ⊢ D₂ ≡ rD₂ : .sort u₂ ∧
                            StoreInv E ℓ sA ∧ StoreInv E ℓ sB ∧ StoreInv E ℓ sC ∧ StoreInv E ℓ sD ∧
                            convM kE ka ℓ fuel n vd₁ vd₂ sA = (true, sB) ∧
                            ∃ vb₁ vb₂,
                              evalM kE ka ℓ fuel b₁ (ρ₁.push (.neutral (.var n vd₁) [])) sB = some (vb₁, sC) ∧
                              applyM kE ka ℓ fuel w₂ (.neutral (.var n vd₁) []) sC = some (vb₂, sD) ∧
                              convM kE ka ℓ fuel (n + 1) vb₁ vb₂ sD = (true, s') := by
                          cases wt₂ with
                          | pi d₂ ρ₂ b₂ =>
                            dsimp only at h
                            cases hrT₂ with | pi hρ₂ hd₂ hb₂ =>
                            cases hevd₂ : evalM kE ka ℓ fuel d₂ ρ₂ st6 with
                            | none => rw [hevd₂] at h; cases h
                            | some q4 =>
                              rw [hevd₂] at h; dsimp only at h
                              obtain ⟨vd₂, st7⟩ := q4
                              have hs7 := ih.eval_inv hs6 hevd₂
                              cases hcd : convM kE ka ℓ fuel n vd₁ vd₂ st7 with
                              | mk domOk st8 =>
                                rw [hcd] at h; dsimp only at h
                                have hs8 := ih.conv_inv hs7 hcd
                                cases domOk with
                                | false => simp at h
                                | true =>
                                  simp only [↓reduceIte] at h
                                  cases hevb₁ : evalM kE ka ℓ fuel b₁ (ρ₁.push (.neutral (.var n vd₁) [])) st8 with
                                  | none => rw [hevb₁] at h; cases h
                                  | some q5 =>
                                    rw [hevb₁] at h; dsimp only at h
                                    obtain ⟨vb₁, st9⟩ := q5
                                    have hs9 := ih.eval_inv hs8 hevb₁
                                    cases happ₂ : applyM kE ka ℓ fuel w₂ (.neutral (.var n vd₁) []) st9 with
                                    | none => rw [happ₂] at h; cases h
                                    | some q6 =>
                                      rw [happ₂] at h; dsimp only at h
                                      obtain ⟨vb₂, st10⟩ := q6
                                      have hs10 := ih.apply_inv hs9 happ₂
                                      have ⟨_, hπ₂⟩ := hr₂_rT₂.regular
                                      have ⟨⟨u₂, hD₂⟩, ⟨v₂, hB₂⟩⟩ := hπ₂.forallE_inv
                                      obtain ⟨rD₂, hrD₂, hdefD₂⟩ := ih.eval hs6 hΓ hd₂ hρ₂ hevd₂
                                      exact ⟨_, _, vd₂, rD₂, u₂, v₂, st7, st8, st9, st10,
                                        rfl, hD₂, hB₂, hrD₂, hdefD₂ _ hD₂, hs7, hs8, hs9, hs10,
                                        hcd, vb₁, vb₂, hevb₁, happ₂, h⟩
                          | lamType vd₂ ρ₂ b₂ =>
                            dsimp only at h
                            cases hrT₂ with | lamType hdom₂ _ _ _ =>
                            cases hcd : convM kE ka ℓ fuel n vd₁ vd₂ st6 with
                            | mk domOk st7 =>
                              rw [hcd] at h; dsimp only at h
                              have hs7 := ih.conv_inv hs6 hcd
                              cases domOk with
                              | false => simp at h
                              | true =>
                                simp only [↓reduceIte] at h
                                cases hevb₁ : evalM kE ka ℓ fuel b₁ (ρ₁.push (.neutral (.var n vd₁) [])) st7 with
                                | none => rw [hevb₁] at h; cases h
                                | some q5 =>
                                  rw [hevb₁] at h; dsimp only at h
                                  obtain ⟨vb₁, st8⟩ := q5
                                  have hs8 := ih.eval_inv hs7 hevb₁
                                  cases happ₂ : applyM kE ka ℓ fuel w₂ (.neutral (.var n vd₁) []) st8 with
                                  | none => rw [happ₂] at h; cases h
                                  | some q6 =>
                                    rw [happ₂] at h; dsimp only at h
                                    obtain ⟨vb₂, st9⟩ := q6
                                    have hs9 := ih.apply_inv hs8 happ₂
                                    have ⟨_, hπ₂⟩ := hr₂_rT₂.regular
                                    have ⟨⟨u₂, hD₂⟩, ⟨v₂, hB₂⟩⟩ := hπ₂.forallE_inv
                                    exact ⟨_, _, vd₂, _, u₂, v₂, st6, st7, st8, st9,
                                      rfl, hD₂, hB₂, hdom₂, hD₂, hs6, hs7, hs8, hs9,
                                      hcd, vb₁, vb₂, hevb₁, happ₂, h⟩
                          | _ => simp at h
                        obtain ⟨D₂, B₂, vd₂, rD₂, u₂, v₂, sA, sB, sC, sD, hrT₂_eq, hD₂, hB₂, hrD₂, heD₂,
                          hsA, hsB, hsC, hsD, hcd, vb₁, vb₂, hevb₁, happ₂, hcb⟩ := hdom₂_ex
                        subst hrT₂_eq
                        have hD12' := ih.conv hsA hΓ hrD₁ hrD₂ heD₁.right heD₂.right hcd
                        have hD12 : E[Γ] ⊢ _ ≡ D₂ : .sort u₁ :=
                          heD₁.trans (hD12'.trans (Defeq.retype hE hΓ heD₂.symm hD12'.right))
                        have hB₂' : E[Γ.snoc _] ⊢ B₂ : .sort v₂ := Defeq.snocConv hD12.symm hB₂
                        have hπ_conv : E[Γ] ⊢ .forallE D₂ B₂ ≡ .forallE _ B₂ : .sort (u₁.imax v₂) :=
                          .forallEDF hD12.symm hB₂ hB₂'
                        have hr₂_pi1 : E[Γ] ⊢ r₂ : .forallE D₁ B₂ := (TypeEq.ofDefEq hπ_conv).conv hr₂_rT₂
                        have hΓ' : E[Γ.snoc D₁] ⊢ ok := hΓ.snoc ⟨u₁, hD₁⟩
                        have hr₂_wk : E[Γ.snoc D₁] ⊢ r₂.wk : .forallE D₁.wk (B₂.wkFrom n) := by
                          simpa [Expr.wk] using hr₂_pi1.wk D₁
                        have heta : E[Γ] ⊢ .lam D₁ (.app r₂.wk (.var (Fin.last n))) ≡ r₂ : .forallE D₁ B₂ :=
                          Defeq.eta hD₁ hB₂' (hD₁.wk D₁) hr₂_wk hr₂_pi1
                        have hvar : E[Γ.snoc D₁] ⊢ .var (Fin.last n) : D₁.wk := by
                          simpa [Ctx.get_last] using hΓ'.var (Fin.last n)
                        have happ_ty : E[Γ.snoc D₁] ⊢ .app r₂.wk (.var (Fin.last n)) : B₂ := by
                          have hB₂_wk : E[(Γ.snoc D₁).snoc D₁.wk] ⊢ B₂.wkFrom n : .sort v₂ := by
                            have ⟨_, hπw⟩ := hr₂_wk.regular
                            have ⟨_, ⟨v₂', h⟩⟩ := hπw.forallE_inv
                            have hsub := h.inst_congr hvar
                            rw [expr_wkFrom_inst_last] at hsub
                            have hv : v₂' = v₂ := (Defeq.uniqTy hE hΓ' hsub hB₂').sort_inj hE hΓ'
                            subst hv; exact h
                          have hinst_eq : (B₂.wkFrom n).inst (.var (Fin.last n)) = B₂ := expr_wkFrom_inst_last B₂
                          have hres := Defeq.appDF (hD₁.wk _) hB₂_wk hr₂_wk hvar (hB₂_wk.inst_congr hvar)
                          rwa [hinst_eq] at hres
                        have hρ₁' := envRep_lift_var hρ₁ hrD₁ (.ofDefEq heD₁)
                        have hx : Val.Rep E (Γ.snoc D₁) (.neutral (.var n vd₁) []) (.var (Fin.last n)) :=
                          .neutral (sp' := []) (.var (Nat.lt_succ_self n) (hrD₁.wk D₁)
                            (by
                              have hw := TypeEq.wkLE (Nat.le_succ n) (.snoc .nil D₁) (.ofDefEq heD₁)
                              have hwk : ∀ x : Expr ζ ℓ n, Expr.wkLE (Nat.le_succ n) x = x.wk := fun x => by
                                simpa using (Expr.wk_wkLE (Nat.le_refl n) x).symm
                              have hlast : (⟨n, Nat.lt_succ_self n⟩ : Var (n + 1)) = Fin.last n := rfl
                              rw [hlast, Ctx.get_last]
                              simpa [hwk] using hw))
                            rfl (fun _ hi => absurd hi (by simp))
                        obtain ⟨rb₁, hrb₁, hdefb₁⟩ := ih.eval hsB hΓ' hb₁ hρ₁' hevb₁
                        obtain ⟨rb₂, hrb₂, hdefb₂⟩ := ih.apply hsC hΓ' (hr₂.wk D₁) hx happ₂
                        have heb₁ := hdefb₁ B₁ hbody₁
                        have heb₂ := hdefb₂ B₂ happ_ty
                        have hcb' := ih.conv hsD hΓ' hrb₁ hrb₂ heb₁.right heb₂.right hcb
                        have hb12 : E[Γ.snoc D₁] ⊢ _ ≡ .app r₂.wk (.var (Fin.last n)) : B₁ :=
                          heb₁.trans (hcb'.trans (Defeq.retype hE hΓ' heb₂.symm hcb'.right))
                        have hlam := Defeq.lamDF hD₁ hB₁ hB₁ hb12 hb12
                        exact hT₁.symm.conv (hlam.trans (Defeq.retype hE hΓ heta hlam.right))
          -- Helper for wildcard branch (`convProofIrrelM` then `convWildcardM`)
          have hwild :
              (let (piOk, st3) := convProofIrrelM ℓ (inferValM kE ka ℓ fuel n)
                 (whnfM kE ka ℓ fuel true n) (convM kE ka ℓ fuel n) w₁ w₂ st2
               if piOk then (true, st3)
               else
                 convWildcardM kE ℓ (evalM kE ka ℓ fuel) (applyM kE ka ℓ fuel)
                   (whnfM kE ka ℓ fuel true n) (inferValM kE ka ℓ fuel n)
                   (convM kE ka ℓ fuel n) w₁ w₂ st3) = (true, s') →
              E[Γ] ⊢ r₁ ≡ r₂ : T₁ := by
            intro hconv
            cases hpi_c : convProofIrrelM ℓ (inferValM kE ka ℓ fuel n)
                (whnfM kE ka ℓ fuel true n) (convM kE ka ℓ fuel n) w₁ w₂ st2 with
            | mk piOk st3 =>
              rw [hpi_c] at hconv; dsimp only at hconv
              have hs3 := (convProofIrrelM_pres (ih.inferVal_pres n) (ih.whnf_pres true n) (ih.conv_pres n) _ _).pres _ _ _ hs2 hpi_c
              cases piOk with
              | true => exact hpi hs2 hpi_c
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hconv
                unfold convWildcardM at hconv
                cases hdef₁_info : getDefInfo kE w₁ with
                | some info₁ =>
                  rcases info₁ with ⟨pos₁, fls₁, val₁, h₁, sp₁⟩
                  cases hdef₂_info : getDefInfo kE w₂ with
                  | some info₂ =>
                    rcases info₂ with ⟨pos₂, fls₂, val₂, h₂, sp₂⟩
                    rw [hdef₁_info, hdef₂_info] at hconv
                    dsimp only at hconv
                    have hsame_inv : ∀ b0 s0,
                        (if (pos₁ == pos₂ && kLevelsEq ℓ fls₁ fls₂) = true then
                          all2ListStore (convM kE ka ℓ fuel n) sp₁ sp₂ st3
                        else (false, st3)) = (b0, s0) → StoreInv E ℓ s0 := by
                      intro b0 s0 hs
                      by_cases hcond : (pos₁ == pos₂ && kLevelsEq ℓ fls₁ fls₂) = true
                      · simp only [hcond, ↓reduceIte] at hs
                        exact (ConvPres.all2ListStore (ih.conv_pres n)).pres _ _ _ hs3 hs
                      · simp only [Bool.not_eq_true] at hcond
                        simp only [hcond, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hs
                        exact hs.2 ▸ hs3
                    cases hsame : (if (pos₁ == pos₂ && kLevelsEq ℓ fls₁ fls₂) = true then
                        all2ListStore (convM kE ka ℓ fuel n) sp₁ sp₂ st3 else (false, st3)) with
                    | mk sameHead st0 =>
                      rw [hsame] at hconv; dsimp only at hconv
                      have hs0 := hsame_inv sameHead st0 hsame
                      cases sameHead with
                      | true =>
                        by_cases hcond : (pos₁ == pos₂ && kLevelsEq ℓ fls₁ fls₂) = true
                        · simp only [hcond, ↓reduceIte] at hsame
                          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                          obtain ⟨rfl, hlvEq⟩ := hcond
                          obtain ⟨rfl, _, _, _⟩ := getDefInfo_eq_some hdef₁_info
                          obtain ⟨rfl, _, _, _⟩ := getDefInfo_eq_some hdef₂_info
                          cases hr₁ with | neutral hhd₁ hlen₁ hsp₁ =>
                          cases hhd₁ with | const hlu₁ hls₁ hdls₁ =>
                          cases hr₂ with | neutral hhd₂ hlen₂ hsp₂ =>
                          cases hhd₂ with | const hlu₂ hls₂ hdls₂ =>
                          have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                          cases hpair
                          have hlv := kLevelsEq_sound hlvEq hls₁ hls₂ hdls₁ hdls₂
                          obtain ⟨_, hspLen, hspConv⟩ :=
                            all2ListStore_eq_true hs3 (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hsame
                          exact applySpine_congr hE hΓ (by omega)
                            (fun h₁t _ => by rw [hlv] at h₁t ⊢; exact h₁t)
                            (fun i hi₁ hi₂ {_ _} h₁t h₂t => by
                              obtain ⟨sa, _, hsa, _, hci⟩ := hspConv i (by omega) (by omega)
                              exact ih.conv hsa hΓ (hsp₁ i (by omega)) (hsp₂ i (by omega)) h₁t h₂t hci)
                            ht₁' ht₂'
                        · simp only [Bool.not_eq_true] at hcond
                          simp only [hcond, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, false_and] at hsame
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hconv
                        by_cases hgt1 : h₁ > h₂
                        · simp only [hgt1, ↓reduceIte] at hconv
                          cases hev : evalM kE ka ℓ fuel val₁ (VEnv.mk fls₁ []) st0 with
                          | none => rw [hev] at hconv; cases hconv
                          | some q1 =>
                            rw [hev] at hconv; dsimp only at hconv
                            cases hfold : foldrSpineMStore (applyM kE ka ℓ fuel) q1.1 sp₁ q1.2 with
                            | none => rw [hfold] at hconv; cases hconv
                            | some q2 =>
                              rw [hfold] at hconv; dsimp only at hconv
                              obtain ⟨hs2', r₁', hr₁', he₁'⟩ :=
                                getDefInfo_unfold_sound hE hkE ih hs0 hΓ hr₁ ht₁' hdef₁_info hev hfold
                              exact he₁'.trans (ih.conv hs2' hΓ hr₁' hr₂ he₁'.right ht₂' hconv)
                        · simp only [hgt1, ↓reduceIte] at hconv
                          by_cases hgt2 : h₂ > h₁
                          · simp only [hgt2, ↓reduceIte] at hconv
                            cases hev : evalM kE ka ℓ fuel val₂ (VEnv.mk fls₂ []) st0 with
                            | none => rw [hev] at hconv; cases hconv
                            | some q1 =>
                              rw [hev] at hconv; dsimp only at hconv
                              cases hfold : foldrSpineMStore (applyM kE ka ℓ fuel) q1.1 sp₂ q1.2 with
                              | none => rw [hfold] at hconv; cases hconv
                              | some q2 =>
                                rw [hfold] at hconv; dsimp only at hconv
                                obtain ⟨hs2', r₂', hr₂', he₂'⟩ :=
                                  getDefInfo_unfold_sound hE hkE ih hs0 hΓ hr₂ ht₂' hdef₂_info hev hfold
                                have hc := ih.conv hs2' hΓ hr₁ hr₂' ht₁' he₂'.right hconv
                                exact hc.trans (Defeq.retype hE hΓ he₂'.symm hc.right)
                          · simp only [hgt2, ↓reduceIte] at hconv
                            cases hev1 : evalM kE ka ℓ fuel val₁ (VEnv.mk fls₁ []) st0 with
                            | none => rw [hev1] at hconv; cases hconv
                            | some q1 =>
                              rw [hev1] at hconv; dsimp only at hconv
                              cases hfold1 : foldrSpineMStore (applyM kE ka ℓ fuel) q1.1 sp₁ q1.2 with
                              | none => rw [hfold1] at hconv; cases hconv
                              | some q2 =>
                                rw [hfold1] at hconv; dsimp only at hconv
                                obtain ⟨hs2', r₁', hr₁', he₁'⟩ :=
                                  getDefInfo_unfold_sound hE hkE ih hs0 hΓ hr₁ ht₁' hdef₁_info hev1 hfold1
                                cases hev2 : evalM kE ka ℓ fuel val₂ (VEnv.mk fls₂ []) q2.2 with
                                | none => rw [hev2] at hconv; cases hconv
                                | some q3 =>
                                  rw [hev2] at hconv; dsimp only at hconv
                                  cases hfold2 : foldrSpineMStore (applyM kE ka ℓ fuel) q3.1 sp₂ q3.2 with
                                  | none => rw [hfold2] at hconv; cases hconv
                                  | some q4 =>
                                    rw [hfold2] at hconv; dsimp only at hconv
                                    obtain ⟨hs4', r₂', hr₂', he₂'⟩ :=
                                      getDefInfo_unfold_sound hE hkE ih hs2' hΓ hr₂ ht₂' hdef₂_info hev2 hfold2
                                    have hc := ih.conv hs4' hΓ hr₁' hr₂' he₁'.right he₂'.right hconv
                                    exact he₁'.trans (hc.trans (Defeq.retype hE hΓ he₂'.symm hc.right))
                  | none =>
                    rw [hdef₁_info, hdef₂_info] at hconv; dsimp only at hconv
                    cases hev : evalM kE ka ℓ fuel val₁ (VEnv.mk fls₁ []) st3 with
                    | none => rw [hev] at hconv; cases hconv
                    | some q1 =>
                      rw [hev] at hconv; dsimp only at hconv
                      cases hfold : foldrSpineMStore (applyM kE ka ℓ fuel) q1.1 sp₁ q1.2 with
                      | none => rw [hfold] at hconv; cases hconv
                      | some q2 =>
                        rw [hfold] at hconv; dsimp only at hconv
                        obtain ⟨hs2', r₁', hr₁', he₁'⟩ :=
                          getDefInfo_unfold_sound hE hkE ih hs3 hΓ hr₁ ht₁' hdef₁_info hev hfold
                        exact he₁'.trans (ih.conv hs2' hΓ hr₁' hr₂ he₁'.right ht₂' hconv)
                | none =>
                  cases hdef₂_info : getDefInfo kE w₂ with
                  | some info₂ =>
                    rcases info₂ with ⟨pos₂, fls₂, val₂, h₂, sp₂⟩
                    rw [hdef₁_info, hdef₂_info] at hconv; dsimp only at hconv
                    cases hev : evalM kE ka ℓ fuel val₂ (VEnv.mk fls₂ []) st3 with
                    | none => rw [hev] at hconv; cases hconv
                    | some q1 =>
                      rw [hev] at hconv; dsimp only at hconv
                      cases hfold : foldrSpineMStore (applyM kE ka ℓ fuel) q1.1 sp₂ q1.2 with
                      | none => rw [hfold] at hconv; cases hconv
                      | some q2 =>
                        rw [hfold] at hconv; dsimp only at hconv
                        obtain ⟨hs2', r₂', hr₂', he₂'⟩ :=
                          getDefInfo_unfold_sound hE hkE ih hs3 hΓ hr₂ ht₂' hdef₂_info hev hfold
                        have hc := ih.conv hs2' hΓ hr₁ hr₂' ht₁' he₂'.right hconv
                        exact hc.trans (Defeq.retype hE hΓ he₂'.symm hc.right)
                  | none =>
                    rw [hdef₁_info, hdef₂_info] at hconv
                    dsimp only at hconv
                    cases hhdEq : convHeadEqM ℓ (convM kE ka ℓ fuel n) w₁ w₂ st3 with
                    | mk hEq st4 =>
                      rw [hhdEq] at hconv; dsimp only at hconv
                      have hs4 := (convHeadEqM_pres (ih.conv_pres n) _ _).pres _ _ _ hs3 hhdEq
                      cases hEq with
                      | true =>
                        -- Rigid neutral head + spine congruence
                        obtain ⟨vh₁, vsp₁, rfl⟩ : ∃ vh₁ vsp₁, w₁ = .neutral vh₁ vsp₁ := by
                          cases w₁ <;> first | exact ⟨_, _, rfl⟩ | simp [convHeadEqM] at hhdEq
                        obtain ⟨vh₂, vsp₂, rfl⟩ : ∃ vh₂ vsp₂, w₂ = .neutral vh₂ vsp₂ := by
                          cases w₂ <;> first | exact ⟨_, _, rfl⟩ | simp [convHeadEqM] at hhdEq
                        unfold convHeadEqM at hhdEq; dsimp only at hhdEq
                        cases hmatchDef : convHeadOnlyM ℓ (convM kE ka ℓ fuel n) vh₁ vh₂ st3 with
                        | mk hRes stMid =>
                        rw [hmatchDef] at hhdEq; dsimp only at hhdEq
                        cases hRes with
                        | false => simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, false_and] at hhdEq
                        | true =>
                          simp only [↓reduceIte] at hhdEq
                          have hsMid : StoreInv E ℓ stMid :=
                            (convHeadEqM_pres (ih.conv_pres n) _ _).pres _ _ _ hs3
                              (show convHeadEqM ℓ (convM kE ka ℓ fuel n) (.neutral vh₁ []) (.neutral vh₂ []) st3 = (true, stMid) by
                                unfold convHeadEqM; dsimp only; rw [hmatchDef]; rfl)
                          obtain ⟨_, hspLen, hspConv⟩ :=
                            all2ListStore_eq_true hsMid (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hhdEq
                          unfold convHeadOnlyM at hmatchDef
                          cases hr₁ with | neutral hhd₁ hlen₁ hsp₁ =>
                          cases hr₂ with | neutral hhd₂ hlen₂ hsp₂ =>
                          refine applySpine_congr hE hΓ (by omega) (fun {Th₁ Th₂} hht₁ hht₂ => ?_)
                            (fun i hi₁ hi₂ {_ _} h₁t h₂t => by
                              obtain ⟨sa, _, hsa, _, hci⟩ := hspConv i (by omega) (by omega)
                              exact ih.conv hsa hΓ (hsp₁ i (by omega)) (hsp₂ i (by omega)) h₁t h₂t hci)
                            ht₁' ht₂'
                          cases hhd₁ with
                          | var hlt₁ _ _ =>
                            cases hhd₂ with
                            | var hlt₂ _ _ =>
                              simp only [Prod.mk.injEq, beq_iff_eq] at hmatchDef
                              obtain ⟨rfl, _⟩ := hmatchDef; exact hht₁
                            | _ => simp at hmatchDef
                          | const hlu₁ hls₁ hdls₁ =>
                            cases hhd₂ with
                            | const hlu₂ hls₂ hdls₂ =>
                              simp only [Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq] at hmatchDef
                              obtain ⟨⟨rfl, hlvEq⟩, _⟩ := hmatchDef
                              have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                              cases hpair
                              have hlv := kLevelsEq_sound hlvEq hls₁ hls₂ hdls₁ hdls₂
                              rw [hlv] at hht₁ ⊢; exact hht₁
                            | _ => simp at hmatchDef
                          | ind hs₁ hlu₁ hls₁ hdls₁ hps₁ hdps₁ his₁ hdis₁ =>
                            cases hhd₂ with
                            | ind hs₂ hlu₂ hls₂ hdls₂ hps₂ hdps₂ his₂ hdis₂ =>
                              dsimp only at hmatchDef
                              split at hmatchDef
                              · rename_i hc
                                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                                obtain ⟨⟨rfl, rfl⟩, hlvEq⟩ := hc
                                have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                                cases hpair
                                have hlv := kLevelsEq_sound hlvEq hls₁ hls₂ hdls₁ hdls₂
                                cases hb1 : all2ArrStore (convM kE ka ℓ fuel n) _ _ st3 with
                                | mk b1 s1 =>
                                  rw [hb1] at hmatchDef; dsimp only at hmatchDef
                                  cases b1 with
                                  | false => simp at hmatchDef
                                  | true =>
                                    simp only [↓reduceIte] at hmatchDef
                                    obtain ⟨hs1', _, hpsConv⟩ :=
                                      all2ArrStore_eq_true hs3 (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hb1
                                    obtain ⟨_, _, hisConv⟩ :=
                                      all2ArrStore_eq_true hs1' (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hmatchDef
                                    rw [hlv] at hht₁ ⊢
                                    have ⟨ps₁', is₁', hps₁', his₁', hT₁⟩ := Defeq.ind_inv hht₁
                                    have ⟨_, _, hps₂', his₂', _⟩ := Defeq.ind_inv hht₂
                                    have hps' := fun p => (hps₁' p).trans (by
                                      obtain ⟨sa, _, hsa, _, hcp⟩ := hpsConv p.val (by omega) (by omega)
                                      exact ih.conv hsa hΓ (hdps₁ p) (hdps₂ p) (hps₁' p).right (hps₂' p).right hcp)
                                    have his' := fun i => (his₁' i).trans (by
                                      obtain ⟨sa, _, hsa, _, hci⟩ := hisConv i.val (by omega) (by omega)
                                      exact ih.conv hsa hΓ (hdis₁ i) (hdis₂ i) (his₁' i).right (his₂' i).right hci)
                                    exact hT₁.symm.conv ((Defeq.indDF hps₁' his₁').symm.trans (Defeq.indDF hps' his'))
                              · simp at hmatchDef
                            | _ => simp at hmatchDef
                          | @ctor _ _ _ ι η _ _ _ _ _ _ hs₁ hc₁ _ _ hlu₁ hls₁ hdls₁ hps₁ hdps₁ hfds₁ hdfds₁ hrec₁ hdrec₁ =>
                            cases hhd₂ with
                            | ctor hs₂ hc₂ hlu₂ hls₂ hdls₂ hps₂ hdps₂ hfds₂ hdfds₂ hrec₂ hdrec₂ =>
                              dsimp only at hmatchDef
                              split at hmatchDef
                              · rename_i hc
                                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                                obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hlvEq⟩ := hc
                                have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                                cases hpair
                                have hlv := kLevelsEq_sound hlvEq hls₁ hls₂ hdls₁ hdls₂
                                cases hb1 : all2ArrStore (convM kE ka ℓ fuel n) _ _ st3 with
                                | mk b1 s1 =>
                                  rw [hb1] at hmatchDef; dsimp only at hmatchDef
                                  cases b1 with | false => simp at hmatchDef | true =>
                                  simp only [↓reduceIte] at hmatchDef
                                  obtain ⟨hs1', _, hpsConv⟩ :=
                                    all2ArrStore_eq_true hs3 (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hb1
                                  cases hb2 : all2ArrStore (convM kE ka ℓ fuel n) _ _ s1 with
                                  | mk b2 s2 =>
                                    rw [hb2] at hmatchDef; dsimp only at hmatchDef
                                    cases b2 with | false => simp at hmatchDef | true =>
                                    simp only [↓reduceIte] at hmatchDef
                                    obtain ⟨hs2', _, hfdsConv⟩ :=
                                      all2ArrStore_eq_true hs1' (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hb2
                                    obtain ⟨_, _, hrecConv⟩ :=
                                      all2ArrStore_eq_true hs2' (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hmatchDef
                                    rw [hlv] at hht₁ ⊢
                                    have hB := hE.inductiveWF η
                                    have ⟨ps₁', fds₁', rec₁', hps₁', hfds₁', hrec₁', _, hT₁⟩ := Defeq.ctor_inv hht₁
                                    have ⟨_, _, _, hps₂', hfds₂', hrec₂', _, _⟩ := Defeq.ctor_inv hht₂
                                    have hps' := fun p => (hps₁' p).trans (by
                                      obtain ⟨sa, _, hsa, _, hcp⟩ := hpsConv p.val (by omega) (by omega)
                                      exact ih.conv hsa hΓ (hdps₁ p) (hdps₂ p) (hps₁' p).right (hps₂' p).right hcp)
                                    have hfds' := fun f => (hfds₁' f).trans (by
                                      obtain ⟨sa, _, hsa, _, hcf⟩ := hfdsConv f.val (by omega) (by omega)
                                      exact ih.conv hsa hΓ (hdfds₁ f) (hdfds₂ f) (hfds₁' f).right (hfds₂' f).right hcf)
                                    have hrec' := fun f => (hrec₁' f).trans (by
                                      obtain ⟨sa, _, hsa, _, hcr⟩ := hrecConv f.val (by omega) (by omega)
                                      exact ih.conv hsa hΓ (hdrec₁ f) (hdrec₂ f) (hrec₁' f).right (hrec₂' f).right hcr)
                                    have hleft := Defeq.ctorDF hps₁' hfds₁' hrec₁'
                                      (fun f => hB.ordinaryFieldExpr_congr _ _ f hps₁' (fun g _ => hfds₁' g))
                                      (fun f => (hB.recursiveFieldExpr_congr _ _ f hps₁' hfds₁').choose_spec)
                                      (Defeq.indDF hps₁' fun i => hB.targetIndex_congr _ _ i hps₁' hfds₁')
                                    have hright := Defeq.ctorDF hps' hfds' hrec'
                                      (fun f => hB.ordinaryFieldExpr_congr _ _ f hps' (fun g _ => hfds' g))
                                      (fun f => (hB.recursiveFieldExpr_congr _ _ f hps' hfds').choose_spec)
                                      (Defeq.indDF hps' fun i => hB.targetIndex_congr _ _ i hps' hfds')
                                    exact hT₁.symm.conv (hleft.symm.trans hright)
                              · simp at hmatchDef
                            | _ => simp at hmatchDef
                          | @recr _ _ ι η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlu₁ hs₁ hls₁ hdls₁ hdl₁
                              hps₁ hdps₁ hms₁ hdms₁ hmins₁ hdmins₁ his₁ hdis₁ hdmaj₁ =>
                            cases hhd₂ with
                            | recr hlu₂ hs₂ hls₂ hdls₂ hdl₂ hps₂ hdps₂ hms₂ hdms₂ hmins₂ hdmins₂ his₂ hdis₂ hdmaj₂ =>
                              dsimp only at hmatchDef
                              split at hmatchDef
                              · rename_i hc
                                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                                obtain ⟨⟨⟨rfl, rfl⟩, hlvEq⟩, hlEq⟩ := hc
                                have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                                cases hpair
                                have hseq := IndSig.sortIdxToSum_inj (hs₁.symm.trans hs₂)
                                subst hseq
                                have hlv := kLevelsEq_sound hlvEq hls₁ hls₂ hdls₁ hdls₂
                                have hl := kLevelEq_sound hlEq hdl₁ hdl₂
                                cases hb1 : all2ArrStore (convM kE ka ℓ fuel n) _ _ st3 with
                                | mk b1 s1 =>
                                  rw [hb1] at hmatchDef; dsimp only at hmatchDef
                                  cases b1 with | false => simp at hmatchDef | true =>
                                  simp only [↓reduceIte] at hmatchDef
                                  obtain ⟨hs1', _, hpsConv⟩ :=
                                    all2ArrStore_eq_true hs3 (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hb1
                                  cases hb2 : all2ArrStore (convM kE ka ℓ fuel n) _ _ s1 with
                                  | mk b2 s2 =>
                                    rw [hb2] at hmatchDef; dsimp only at hmatchDef
                                    cases b2 with | false => simp at hmatchDef | true =>
                                    simp only [↓reduceIte] at hmatchDef
                                    obtain ⟨hs2', _, hmsConv⟩ :=
                                      all2ArrStore_eq_true hs1' (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hb2
                                    cases hb3 : all2ArrStore (convM kE ka ℓ fuel n) _ _ s2 with
                                    | mk b3 s3 =>
                                      rw [hb3] at hmatchDef; dsimp only at hmatchDef
                                      cases b3 with | false => simp at hmatchDef | true =>
                                      simp only [↓reduceIte] at hmatchDef
                                      obtain ⟨hs3', _, hminsConv⟩ :=
                                        all2ArrStore_eq_true hs2' (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hb3
                                      cases hb4 : all2ArrStore (convM kE ka ℓ fuel n) _ _ s3 with
                                      | mk b4 s4 =>
                                        rw [hb4] at hmatchDef; dsimp only at hmatchDef
                                        cases b4 with | false => simp at hmatchDef | true =>
                                        simp only [↓reduceIte] at hmatchDef
                                        obtain ⟨hs4', _, hisConv⟩ :=
                                          all2ArrStore_eq_true hs3' (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hb4
                                        rw [hlv, hl] at hht₁ ⊢
                                        have hB := hE.inductiveWF η
                                        have ⟨ps₁', ms₁', mins₁', is₁', maj₁', hallowed, hps₁', hms₁', hmins₁', his₁', hmaj₁', hres₁', hT₁⟩ :=
                                          Defeq.recr_inv hht₁
                                        have ⟨_, _, _, _, _, _, hps₂', hms₂', hmins₂', his₂', hmaj₂', _, _⟩ :=
                                          Defeq.recr_inv hht₂
                                        have hps' := fun p => (hps₁' p).trans (by
                                          obtain ⟨sa, _, hsa, _, hcp⟩ := hpsConv p.val (by omega) (by omega)
                                          exact ih.conv hsa hΓ (hdps₁ p) (hdps₂ p) (hps₁' p).right (hps₂' p).right hcp)
                                        have hms' := fun t => (hms₁' t).trans (by
                                          obtain ⟨sa, _, hsa, _, hcm⟩ := hmsConv (ι.motiveIdx t)
                                            (by have := ι.motiveIdx_lt t; omega) (by have := ι.motiveIdx_lt t; omega)
                                          exact ih.conv hsa hΓ (hdms₁ t) (hdms₂ t) (hms₁' t).right (hms₂' t).right hcm)
                                        have hmins' := fun t c => (hmins₁' t c).trans (by
                                          obtain ⟨sa, _, hsa, _, hcm⟩ := hminsConv (ι.minorIdx t c)
                                            (by have := ι.minorIdx_lt t c; omega) (by have := ι.minorIdx_lt t c; omega)
                                          exact ih.conv hsa hΓ (hdmins₁ t c) (hdmins₂ t c) (hmins₁' t c).right (hmins₂' t c).right hcm)
                                        have his' := fun i => (his₁' i).trans (by
                                          obtain ⟨sa, _, hsa, _, hci⟩ := hisConv i.val (by omega) (by omega)
                                          exact ih.conv hsa hΓ (hdis₁ i) (hdis₂ i) (his₁' i).right (his₂' i).right hci)
                                        have hmaj' := hmaj₁'.trans (ih.conv hs4' hΓ hdmaj₁ hdmaj₂ hmaj₁'.right hmaj₂'.right hmatchDef)
                                        have hres' := hB.motiveResult_congr _ hΓ hps' (hms' _) his' hmaj'
                                        exact hT₁.symm.conv
                                          ((Defeq.recrDF hallowed hps₁' hms₁' hmins₁' his₁' hmaj₁' hres₁').symm.trans
                                            (Defeq.recrDF hallowed hps' hms' hmins' his' hmaj' hres'))
                              · simp at hmatchDef
                            | _ => simp at hmatchDef
                          | @structProj _ _ _ _ η₁ hs₁ _ hst₁ hf₁ _ _ _ _ _ _ hlu₁ hls₁ hdls₁ hps₁ hdps₁ hdmaj₁ =>
                            cases hhd₂ with
                            | structProj hs₂ hst₂ hf₂ hlu₂ hls₂ hdls₂ hps₂ hdps₂ hdmaj₂ =>
                              dsimp only at hmatchDef
                              split at hmatchDef
                              · rename_i hc
                                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                                obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hlvEq⟩ := hc
                                have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                                cases hpair
                                obtain rfl := hst₁.ctor_unique ‹Fin _›
                                have hlv := kLevelsEq_sound hlvEq hls₁ hls₂ hdls₁ hdls₂
                                cases hb1 : all2ArrStore (convM kE ka ℓ fuel n) _ _ st3 with
                                | mk b1 s1 =>
                                  rw [hb1] at hmatchDef; dsimp only at hmatchDef
                                  cases b1 with | false => simp at hmatchDef | true =>
                                  simp only [↓reduceIte] at hmatchDef
                                  obtain ⟨hs1', _, hpsConv⟩ :=
                                    all2ArrStore_eq_true hs3 (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hb1
                                  rw [hlv] at hht₁ ⊢
                                  rw [hst₁.projTerm_eq_recr] at hht₁
                                  rw [hst₂.projTerm_eq_recr] at hht₂
                                  have ⟨ps₁', _, _, is₁', maj₁', _, hps₁', _, _, _, hmaj₁', _, _⟩ := Defeq.recr_inv hht₁
                                  have ⟨_, _, _, _, _, _, hps₂', _, _, _, hmaj₂', _, _⟩ := Defeq.recr_inv hht₂
                                  have hps' := fun p => (hps₁' p).trans (by
                                    obtain ⟨sa, _, hsa, _, hcp⟩ := hpsConv p.val (by omega) (by omega)
                                    exact ih.conv hsa hΓ (hdps₁ p) (hdps₂ p) (hps₁' p).right (hps₂' p).right hcp)
                                  have hind : is₁' = hst₁.indices := funext hst₁.no_indices.elim
                                  rw [Inductive.sortType_inl, hind] at hmaj₁'
                                  have hmaj' := hmaj₁'.trans (ih.conv hs1' hΓ hdmaj₁ hdmaj₂ hmaj₁'.right hmaj₂'.right hmatchDef)
                                  have hleft := hst₁.projTerm_congr (hE.inductiveWF _) ⟨_, hf₁⟩ hps₁' hmaj₁'
                                  have hright := hst₁.projTerm_congr (hE.inductiveWF _) ⟨_, hf₁⟩ hps' hmaj'
                                  rw [← hst₁.projTerm_eq_recr] at hht₁
                                  exact Defeq.retype hE hΓ (hleft.symm.trans hright) hht₁
                              · simp at hmatchDef
                            | @proj _ _ _ _ η₂ _ hs₂ c₂ hi₂ ls₂ v₂ ps₂ _ fieldIdx₂ _ _ hluU₂ hlu₂ hfi₂ hOK₂ hdmaj₂ =>
                              cases fieldIdx₂ with
                              | inr _ =>
                                simp only [Sum.map_inr] at hfi₂; subst hfi₂; simp at hmatchDef
                              | inl f₂ =>
                                simp only [Sum.map_inl] at hfi₂; subst hfi₂
                                dsimp only at hmatchDef
                                split at hmatchDef
                                · rename_i hc
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hc
                                  obtain ⟨⟨rfl, rfl⟩, hfeq⟩ := hc
                                  cases Option.some.inj (hlu₂.symm.trans hlu₁)
                                  obtain rfl := hst₁.ctor_unique c₂
                                  have hfEq' : (⟨_, hf₁⟩ : Fin _) = f₂ := Fin.ext hfeq
                                  subst hfEq'
                                  have hB := hE.inductiveWF η₁
                                  rw [hst₁.projTerm_eq_recr] at hht₁
                                  have ⟨ps₁', _, _, is₁', maj₁', _, hps₁', _, _, _, hmaj₁', _, _⟩ := Defeq.recr_inv hht₁
                                  have ⟨ps₂', _, _, is₂', maj₂', _, hps₂', _, _, _, hmaj₂', _, _⟩ := Defeq.recr_inv hht₂
                                  have hind₁ : is₁' = hst₁.indices := funext hst₁.no_indices.elim
                                  have hind₂ : is₂' = hi₂.elim := funext hi₂.elim
                                  rw [Inductive.sortType_inl, hind₁] at hmaj₁'
                                  rw [Inductive.sortType_inl, hind₂] at hmaj₂'
                                  have hmajConv := ih.conv hs3 hΓ hdmaj₁ hdmaj₂ hmaj₁'.right hmaj₂'.right hmatchDef
                                  have htyEq : E[Γ] ⊢ .ind η₁ _ (fun j => ⟦_⟧) ps₁' hst₁.indices ≡
                                      .ind η₁ _ ls₂ ps₂' hi₂.elim typ :=
                                    Defeq.uniqTy hE hΓ hmajConv.right hmaj₂'.right
                                  have htyDef : E[Γ] ⊢ .ind η₁ _ (fun j => ⟦_⟧) ps₁' hst₁.indices ≡
                                      .ind η₁ _ ls₂ ps₂' hi₂.elim : .sort (E.get η₁).block.level{fun j => ⟦_⟧} :=
                                    typeEq_sort_left hE hΓ htyEq (Defeq.indDF (fun p => (hps₁' p).left) hst₁.no_indices.elim)
                                  have ⟨hlevEq, hpsEq, _⟩ := Defeq.ind_inj hE hΓ htyDef
                                  subst hlevEq
                                  have hps12 : ∀ p, E[Γ] ⊢ ps₁' p ≡ ps₂ p : (E.get η₁).block.paramType (fun j => ⟦_⟧) ps₁' p := fun p =>
                                    have hmid := Defeq.retype hE hΓ (hpsEq p).choose_spec (hps₁' p).left
                                    hmid.trans (Defeq.retype hE hΓ (hps₂' p) hmid.right)
                                  have hps2u : ∀ p, E[Γ] ⊢ ps₂ p : _ := fun p => hB.paramType_conv p hps₂'
                                  have hmaj₂Ty := (TypeEq.ofDefEq (Defeq.indDF (is₁ := hi₂.elim) (is₂ := hi₂.elim) hps₂' fun i => hi₂.elim i)).conv hmaj₂'.right
                                  have hisEq : (hi₂.elim : Fin _ → Expr ζ ℓ n) = hst₁.no_indices.elim := funext hi₂.elim
                                  rw [hisEq] at hmaj₂Ty
                                  have hleft := hst₁.projTerm_congr hB ⟨_, hf₁⟩ hps₁' hmaj₁'
                                  have hright := hst₁.projTerm_congr hB ⟨_, hf₁⟩ hps12 (hmaj₁'.trans hmajConv)
                                  have hstCongr := hleft.symm.trans hright
                                  have hbridge := (hOK₂.defeq_structProj hst₁ ⟨_, hf₁⟩ hE hΓ hps2u hmaj₂Ty).symm
                                  rw [← hst₁.projTerm_eq_recr] at hht₁
                                  exact Defeq.retype hE hΓ (hstCongr.trans (Defeq.retype hE hΓ hbridge hstCongr.right)) hht₁
                                · simp at hmatchDef
                            | _ => simp at hmatchDef
                          | quot hlu₁ hl₁ hα₁ hr₁' =>
                            cases hhd₂ with
                            | quot hlu₂ hl₂ hα₂ hr₂' =>
                              dsimp only at hmatchDef
                              split at hmatchDef
                              · rename_i hc
                                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                                obtain ⟨rfl, hlEq⟩ := hc
                                have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                                cases hpair
                                have hl := kLevelEq_sound hlEq hl₁ hl₂
                                cases hb1 : convM kE ka ℓ fuel n _ _ st3 with
                                | mk b1 s1 =>
                                  rw [hb1] at hmatchDef; dsimp only at hmatchDef
                                  cases b1 with | false => simp at hmatchDef | true =>
                                  simp only [↓reduceIte] at hmatchDef
                                  have hs1' := ih.conv_inv hs3 hb1
                                  rw [hl] at hht₁ ⊢
                                  have ⟨hαt₁, hrt₁⟩ := Defeq.quot_formation_inv hht₁
                                  have ⟨hαt₂, hrt₂⟩ := Defeq.quot_formation_inv hht₂
                                  exact hht₁.quot_inv.symm.conv
                                    (.quotDF (ih.conv hs3 hΓ hα₁ hα₂ hαt₁ hαt₂ hb1)
                                      (ih.conv hs1' hΓ hr₁' hr₂' hrt₁ hrt₂ hmatchDef))
                              · simp at hmatchDef
                            | _ => simp at hmatchDef
                          | quotMk hlu₁ hl₁ hα₁ hr₁' ha₁ =>
                            cases hhd₂ with
                            | quotMk hlu₂ hl₂ hα₂ hr₂' ha₂ =>
                              dsimp only at hmatchDef
                              split at hmatchDef
                              · rename_i hc
                                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                                obtain ⟨rfl, hlEq⟩ := hc
                                have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                                cases hpair
                                have hl := kLevelEq_sound hlEq hl₁ hl₂
                                cases hb1 : convM kE ka ℓ fuel n _ _ st3 with
                                | mk b1 s1 =>
                                  rw [hb1] at hmatchDef; dsimp only at hmatchDef
                                  cases b1 with | false => simp at hmatchDef | true =>
                                  simp only [↓reduceIte] at hmatchDef
                                  have hs1' := ih.conv_inv hs3 hb1
                                  cases hb2 : convM kE ka ℓ fuel n _ _ s1 with
                                  | mk b2 s2 =>
                                    rw [hb2] at hmatchDef; dsimp only at hmatchDef
                                    cases b2 with | false => simp at hmatchDef | true =>
                                    simp only [↓reduceIte] at hmatchDef
                                    have hs2' := ih.conv_inv hs1' hb2
                                    rw [hl] at hht₁ ⊢
                                    have ⟨α₁', r₁', a₁', hα₁', hr₁'', ha₁', hT₁⟩ := Defeq.quotMk_prem hht₁
                                    have ⟨_, _, _, hα₂', hr₂'', ha₂', _⟩ := Defeq.quotMk_prem hht₂
                                    have hα' := hα₁'.trans (ih.conv hs3 hΓ hα₁ hα₂ hα₁'.right hα₂'.right hb1)
                                    have hr' := hr₁''.trans (ih.conv hs1' hΓ hr₁' hr₂' hr₁''.right hr₂''.right hb2)
                                    have ha' := ha₁'.trans (ih.conv hs2' hΓ ha₁ ha₂ ha₁'.right ha₂'.right hmatchDef)
                                    exact hT₁.symm.conv ((Defeq.quotMkDF hα₁' hr₁'' ha₁').symm.trans (Defeq.quotMkDF hα' hr' ha'))
                              · simp at hmatchDef
                            | _ => simp at hmatchDef
                          | quotLift hlu₁ hl₁₁ hl₁₂ hα₁ hr₁' hβ₁ hf₁ hh₁ ha₁ =>
                            cases hhd₂ with
                            | quotLift hlu₂ hl₂₁ hl₂₂ hα₂ hr₂' hβ₂ hf₂ hh₂ ha₂ =>
                              dsimp only at hmatchDef
                              split at hmatchDef
                              · rename_i hc
                                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                                obtain ⟨⟨rfl, hl₁Eq⟩, hl₂Eq⟩ := hc
                                have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                                cases hpair
                                have hl₁ := kLevelEq_sound hl₁Eq hl₁₁ hl₂₁
                                have hl₂ := kLevelEq_sound hl₂Eq hl₁₂ hl₂₂
                                cases hb1 : convM kE ka ℓ fuel n _ _ st3 with
                                | mk b1 s1 =>
                                  rw [hb1] at hmatchDef; dsimp only at hmatchDef
                                  cases b1 with | false => simp at hmatchDef | true =>
                                  simp only [↓reduceIte] at hmatchDef
                                  have hs1' := ih.conv_inv hs3 hb1
                                  cases hb2 : convM kE ka ℓ fuel n _ _ s1 with
                                  | mk b2 s2 =>
                                    rw [hb2] at hmatchDef; dsimp only at hmatchDef
                                    cases b2 with | false => simp at hmatchDef | true =>
                                    simp only [↓reduceIte] at hmatchDef
                                    have hs2' := ih.conv_inv hs1' hb2
                                    cases hb3 : convM kE ka ℓ fuel n _ _ s2 with
                                    | mk b3 s3 =>
                                      rw [hb3] at hmatchDef; dsimp only at hmatchDef
                                      cases b3 with | false => simp at hmatchDef | true =>
                                      simp only [↓reduceIte] at hmatchDef
                                      have hs3' := ih.conv_inv hs2' hb3
                                      cases hb4 : convM kE ka ℓ fuel n _ _ s3 with
                                      | mk b4 s4 =>
                                        rw [hb4] at hmatchDef; dsimp only at hmatchDef
                                        cases b4 with | false => simp at hmatchDef | true =>
                                        simp only [↓reduceIte] at hmatchDef
                                        have hs4' := ih.conv_inv hs3' hb4
                                        cases hb5 : convM kE ka ℓ fuel n _ _ s4 with
                                        | mk b5 s5 =>
                                          rw [hb5] at hmatchDef; dsimp only at hmatchDef
                                          cases b5 with | false => simp at hmatchDef | true =>
                                          simp only [↓reduceIte] at hmatchDef
                                          have hs5' := ih.conv_inv hs4' hb5
                                          rw [hl₁, hl₂] at hht₁ ⊢
                                          have ⟨α₁', r₁', β₁', f₁', h₁', a₁', hα₁', hr₁'', hβ₁', hf₁', hh₁', ha₁', hT₁⟩ :=
                                            Defeq.quotLift_prem hht₁
                                          have ⟨_, _, _, _, _, _, hα₂', hr₂'', hβ₂', hf₂', hh₂', ha₂', _⟩ :=
                                            Defeq.quotLift_prem hht₂
                                          have hα' := hα₁'.trans (ih.conv hs3 hΓ hα₁ hα₂ hα₁'.right hα₂'.right hb1)
                                          have hr' := hr₁''.trans (ih.conv hs1' hΓ hr₁' hr₂' hr₁''.right hr₂''.right hb2)
                                          have hβ' := hβ₁'.trans (ih.conv hs2' hΓ hβ₁ hβ₂ hβ₁'.right hβ₂'.right hb3)
                                          have hf' := hf₁'.trans (ih.conv hs3' hΓ hf₁ hf₂ hf₁'.right hf₂'.right hb4)
                                          have hh' := hh₁'.trans (ih.conv hs4' hΓ hh₁ hh₂ hh₁'.right hh₂'.right hb5)
                                          have ha' := ha₁'.trans (ih.conv hs5' hΓ ha₁ ha₂ ha₁'.right ha₂'.right hmatchDef)
                                          exact hT₁.symm.conv
                                            ((Defeq.quotLiftDF hα₁' hr₁'' hβ₁' hf₁' hh₁' ha₁').symm.trans
                                              (Defeq.quotLiftDF hα' hr' hβ' hf' hh' ha'))
                              · simp at hmatchDef
                            | _ => simp at hmatchDef
                          | quotInd hlu₁ hl₁ hα₁ hr₁' hβ₁ hf₁ ha₁ =>
                            cases hhd₂ with
                            | quotInd hlu₂ hl₂ hα₂ hr₂' hβ₂ hf₂ ha₂ =>
                              dsimp only at hmatchDef
                              split at hmatchDef
                              · rename_i hc
                                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                                obtain ⟨rfl, hlEq⟩ := hc
                                have hpair := Option.some.inj (hlu₁.symm.trans hlu₂)
                                cases hpair
                                have hl := kLevelEq_sound hlEq hl₁ hl₂
                                cases hb1 : convM kE ka ℓ fuel n _ _ st3 with
                                | mk b1 s1 =>
                                  rw [hb1] at hmatchDef; dsimp only at hmatchDef
                                  cases b1 with | false => simp at hmatchDef | true =>
                                  simp only [↓reduceIte] at hmatchDef
                                  have hs1' := ih.conv_inv hs3 hb1
                                  cases hb2 : convM kE ka ℓ fuel n _ _ s1 with
                                  | mk b2 s2 =>
                                    rw [hb2] at hmatchDef; dsimp only at hmatchDef
                                    cases b2 with | false => simp at hmatchDef | true =>
                                    simp only [↓reduceIte] at hmatchDef
                                    have hs2' := ih.conv_inv hs1' hb2
                                    cases hb3 : convM kE ka ℓ fuel n _ _ s2 with
                                    | mk b3 s3 =>
                                      rw [hb3] at hmatchDef; dsimp only at hmatchDef
                                      cases b3 with | false => simp at hmatchDef | true =>
                                      simp only [↓reduceIte] at hmatchDef
                                      have hs3' := ih.conv_inv hs2' hb3
                                      cases hb4 : convM kE ka ℓ fuel n _ _ s3 with
                                      | mk b4 s4 =>
                                        rw [hb4] at hmatchDef; dsimp only at hmatchDef
                                        cases b4 with | false => simp at hmatchDef | true =>
                                        simp only [↓reduceIte] at hmatchDef
                                        have hs4' := ih.conv_inv hs3' hb4
                                        rw [hl] at hht₁ ⊢
                                        have ⟨α₁', r₁', β₁', f₁', a₁', hα₁', hr₁'', hβ₁', hf₁', ha₁', hres₁', hT₁⟩ :=
                                          Defeq.quotInd_prem hht₁
                                        have ⟨_, _, _, _, _, hα₂', hr₂'', hβ₂', hf₂', ha₂', _, _⟩ :=
                                          Defeq.quotInd_prem hht₂
                                        have hα' := hα₁'.trans (ih.conv hs3 hΓ hα₁ hα₂ hα₁'.right hα₂'.right hb1)
                                        have hr' := hr₁''.trans (ih.conv hs1' hΓ hr₁' hr₂' hr₁''.right hr₂''.right hb2)
                                        have hβ' := hβ₁'.trans (ih.conv hs2' hΓ hβ₁ hβ₂ hβ₁'.right hβ₂'.right hb3)
                                        have hf' := hf₁'.trans (ih.conv hs3' hΓ hf₁ hf₂ hf₁'.right hf₂'.right hb4)
                                        have ha' := ha₁'.trans (ih.conv hs4' hΓ ha₁ ha₂ ha₁'.right ha₂'.right hmatchDef)
                                        have ⟨_, hm⟩ := hβ₁'.regular
                                        have ⟨⟨_, hq⟩, ⟨_, hp⟩⟩ := hm.forallE_inv
                                        have hres' : E[Γ] ⊢ .app β₁' a₁' ≡ .app _ _ : .prop :=
                                          .appDF hq hp hβ' ha' (hp.inst_congr ha')
                                        exact hT₁.symm.conv
                                          ((Defeq.quotIndDF hα₁' hr₁'' hβ₁' hf₁' ha₁' hres₁').symm.trans
                                            (Defeq.quotIndDF hα' hr' hβ' hf' ha' hres'))
                              · simp at hmatchDef
                            | _ => simp at hmatchDef
                          | natLit hlu₁ =>
                            cases hhd₂ with
                            | natLit hlu₂ =>
                              simp only [Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq] at hmatchDef
                              obtain ⟨⟨rfl, rfl⟩, _⟩ := hmatchDef
                              cases Option.some.inj (hlu₁.symm.trans hlu₂)
                              exact hht₁
                            | _ => simp at hmatchDef
                          | strLit hN₁ hL₁ hC₁ hON₁ hOL₁ =>
                            cases hhd₂ with
                            | strLit hN₂ hL₂ hC₂ hON₂ hOL₂ =>
                              simp only [Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq] at hmatchDef
                              obtain ⟨⟨rfl, rfl⟩, _⟩ := hmatchDef
                              cases Option.some.inj (hN₁.symm.trans hN₂)
                              cases Option.some.inj (hL₁.symm.trans hL₂)
                              cases Option.some.inj (hC₁.symm.trans hC₂)
                              cases Option.some.inj (hON₁.symm.trans hON₂)
                              cases Option.some.inj (hOL₁.symm.trans hOL₂)
                              exact hht₁
                            | _ => simp at hmatchDef
                          | @proj pu₁ p₁ s₁ ι₁ η₁ ηU₁ hs₁ c₁ hi₁ ls₁ v₁ ps₁ _ fieldIdx₁ _ _ hluU₁ hlu₁ hfi₁ hOK₁ hdmaj₁ =>
                            cases hhd₂ with
                            | @proj pu₂ p₂ s₂ ι₂ η₂ ηU₂ hs₂ c₂ hi₂ ls₂ v₂ ps₂ _ fieldIdx₂ _ _ hluU₂ hlu₂ hfi₂ hOK₂ hdmaj₂ =>
                              dsimp only at hmatchDef
                              split at hmatchDef
                              · rename_i hc
                                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                                obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hfiEq⟩ := hc
                                cases Option.some.inj (hluU₁.symm.trans hluU₂)
                                cases Option.some.inj (hlu₁.symm.trans hlu₂)
                                obtain rfl := hOK₁.ctorUnique c₂
                                have hfi' : Sum.map Fin.val Fin.val fieldIdx₁ = Sum.map Fin.val Fin.val fieldIdx₂ := by
                                  rw [← hfi₁, ← hfi₂]; exact hfiEq
                                have hfieldEq : fieldIdx₁ = fieldIdx₂ := by
                                  cases fieldIdx₁ <;> cases fieldIdx₂ <;> simp [Fin.ext_iff] at hfi' ⊢ <;> exact hfi'
                                subst hfieldEq
                                exact canonicalProjTerm_coherent hE hΓ hOK₁ hOK₂ hht₁ hht₂
                                  (fun h₁ h₂ => ih.conv hs3 hΓ hdmaj₁ hdmaj₂ h₁ h₂ hmatchDef)
                              · simp at hmatchDef
                            | @structProj p₂ s₂ f₂ ι₂ η₂ hs₂ c₂ hst₂ hf₂ _ _ _ _ _ _ hlu₂ _ _ _ _ hdmaj₂ =>
                              cases fieldIdx₁ with
                              | inr _ =>
                                simp only [Sum.map_inr] at hfi₁; subst hfi₁; simp at hmatchDef
                              | inl f₁ =>
                                simp only [Sum.map_inl] at hfi₁; subst hfi₁
                                dsimp only at hmatchDef
                                split at hmatchDef
                                · rename_i hc
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hc
                                  obtain ⟨⟨rfl, rfl⟩, hfeq⟩ := hc
                                  cases Option.some.inj (hlu₁.symm.trans hlu₂)
                                  obtain rfl := hst₂.ctor_unique c₁
                                  have hfEq' : f₁ = ⟨_, hf₂⟩ := Fin.ext hfeq
                                  subst hfEq'
                                  have hB := hE.inductiveWF η₁
                                  rw [hst₂.projTerm_eq_recr] at hht₂
                                  have ⟨ps₁', _, _, is₁', maj₁', _, hps₁', _, _, _, hmaj₁', _, _⟩ := Defeq.recr_inv hht₁
                                  have ⟨ps₂', _, _, is₂', maj₂', _, hps₂', _, _, _, hmaj₂', _, _⟩ := Defeq.recr_inv hht₂
                                  have hind₁ : is₁' = hi₁.elim := funext hi₁.elim
                                  have hind₂ : is₂' = hst₂.indices := funext hst₂.no_indices.elim
                                  rw [Inductive.sortType_inl, hind₁] at hmaj₁'
                                  rw [Inductive.sortType_inl, hind₂] at hmaj₂'
                                  have hmajConv := ih.conv hs3 hΓ hdmaj₁ hdmaj₂ hmaj₁'.right hmaj₂'.right hmatchDef
                                  have htyEq : E[Γ] ⊢ .ind η₁ ⟨s₁, hs₁⟩ ls₁ ps₁' hi₁.elim ≡
                                      .ind η₁ ⟨s₁, hs₁⟩ (fun j => ⟦_⟧) ps₂' hst₂.indices typ :=
                                    Defeq.uniqTy hE hΓ hmajConv.right hmaj₂'.right
                                  have htyDef : E[Γ] ⊢ .ind η₁ ⟨s₁, hs₁⟩ ls₁ ps₁' hi₁.elim ≡
                                      .ind η₁ ⟨s₁, hs₁⟩ (fun j => ⟦_⟧) ps₂' hst₂.indices : .sort (E.get η₁).block.level{ls₁} :=
                                    typeEq_sort_left hE hΓ htyEq (Defeq.indDF (fun p => (hps₁' p).left) hi₁.elim)
                                  have ⟨hlevEq, hpsEq, _⟩ := Defeq.ind_inj hE hΓ htyDef
                                  subst hlevEq
                                  have hps1u : ∀ p, E[Γ] ⊢ ps₁ p : _ := fun p => hB.paramType_conv p hps₁'
                                  have hps12 : ∀ p, E[Γ] ⊢ ps₁ p ≡ _ : (E.get η₁).block.paramType _ ps₁ p := fun p =>
                                    have hmid := Defeq.retype hE hΓ (hpsEq p).choose_spec (hps₁' p).left
                                    Defeq.retype hE hΓ (((hps₁' p).symm.trans hmid).trans (Defeq.retype hE hΓ (hps₂' p) hmid.right)) (hps1u p)
                                  have hmaj₁Ty : E[Γ] ⊢ _ : .ind η₁ ⟨s₁, hs₁⟩ _ ps₁ hst₂.no_indices.elim :=
                                    (TypeEq.ofDefEq (Defeq.indDF hps₁' fun i => hi₁.elim i)).conv hmaj₁'.right
                                  have hmaj12 : E[Γ] ⊢ _ ≡ _ : .ind η₁ ⟨s₁, hs₁⟩ _ ps₁ hst₂.indices :=
                                    (TypeEq.ofDefEq (Defeq.indDF hps₁' fun i => hi₁.elim i)).conv hmajConv
                                  have hbridge := hOK₁.defeq_structProj hst₂ ⟨_, hf₂⟩ hE hΓ hps1u hmaj₁Ty
                                  have hstCongr := hst₂.projTerm_congr hB ⟨_, hf₂⟩ hps12 hmaj12
                                  exact Defeq.retype hE hΓ (hbridge.trans (Defeq.retype hE hΓ hstCongr hbridge.right)) hht₁
                                · simp at hmatchDef
                            | _ => simp at hmatchDef
                      | false =>
                        -- NatLit/Ctor expansion, StrLit expansion, and Structure / unit η (removable check #10)
                        simp only [Bool.false_eq_true, ↓reduceIte] at hconv
                        have hstructEta :
                            (match inferValM kE ka ℓ fuel n w₁ st4 with
                            | some (t₁, st5) =>
                              match inferValM kE ka ℓ fuel n w₂ st5 with
                              | some (t₂, st6) =>
                                match whnfM kE ka ℓ fuel true n t₁ st6 with
                                | some (.neutral (.ind pos s fls vps _) [], st7) =>
                                  if s == 0 then
                                    match kE[pos]? with
                                    | some (.inductive kI) =>
                                      if kI.isStructure then
                                        let (tyEq, st8) := convM kE ka ℓ fuel n (.neutral (.ind pos 0 fls vps #[]) []) t₂ st7
                                        if tyEq then
                                          match kI.ctors[0]?.bind (·[0]?) with
                                          | some kc =>
                                            if kc.ordinary.isEmpty then (true, st8)
                                            else if isMatchingStructCtor pos kc.ordinary.size w₁ ||
                                                isMatchingStructCtor pos kc.ordinary.size w₂ then
                                              let ps₁ := Array.ofFn fun f : Fin kc.ordinary.size =>
                                                Val.neutral (.structProj pos 0 f.val fls vps w₁) []
                                              let ps₂ := Array.ofFn fun f : Fin kc.ordinary.size =>
                                                Val.neutral (.structProj pos 0 f.val fls vps w₂) []
                                              all2ArrStore (convM kE ka ℓ fuel n) ps₁ ps₂ st8
                                            else (false, st8)
                                          | none => (false, st8)
                                        else (false, st8)
                                      else (false, st7)
                                    | _ => (false, st7)
                                  else (false, st7)
                                | some (_, st7) => (false, st7)
                                | none => (false, st6)
                              | none => (false, st5)
                            | none => (false, st4)) = (true, s') → E[Γ] ⊢ r₁ ≡ r₂ : T₁ := by
                          intro hconv
                          cases hi₁ : inferValM kE ka ℓ fuel n w₁ st4 with
                        | none => rw [hi₁] at hconv; cases hconv
                        | some q1 =>
                          rw [hi₁] at hconv; dsimp only at hconv
                          obtain ⟨t₁, st5⟩ := q1
                          have hs5 := ih.inferVal_inv hs4 hi₁
                          cases hi₂ : inferValM kE ka ℓ fuel n w₂ st5 with
                          | none => rw [hi₂] at hconv; cases hconv
                          | some q2 =>
                            rw [hi₂] at hconv; dsimp only at hconv
                            obtain ⟨t₂, st6⟩ := q2
                            have hs6 := ih.inferVal_inv hs5 hi₂
                            cases hwt₁ : whnfM kE ka ℓ fuel true n t₁ st6 with
                            | none => rw [hwt₁] at hconv; cases hconv
                            | some q3 =>
                              rw [hwt₁] at hconv; dsimp only at hconv
                              obtain ⟨wt₁, st7⟩ := q3
                              have hs7 := ih.whnf_inv hs6 hwt₁
                              cases wt₁ with
                              | neutral vh sp =>
                                cases sp with
                                | cons _ _ => simp at hconv
                                | nil =>
                                  cases vh with
                                  | ind pos s fls vps vis =>
                                    by_cases hs0_b : (s == 0) = true
                                    · simp only [hs0_b, ↓reduceIte] at hconv
                                      simp only [beq_iff_eq] at hs0_b; subst hs0_b
                                      cases hkI : kE[pos]? with
                                      | none => simp [hkI] at hconv
                                      | some ent =>
                                        simp only [hkI] at hconv
                                        cases ent with
                                        | «inductive» kI =>
                                          by_cases hst_b : kI.isStructure = true
                                          · simp only [hst_b, ↓reduceIte] at hconv
                                            cases hct₂ : convM kE ka ℓ fuel n (.neutral (.ind pos 0 fls vps #[]) []) t₂ st7 with
                                            | mk tyEq st8 =>
                                              rw [hct₂] at hconv; dsimp only at hconv
                                              have hs8 := ih.conv_inv hs7 hct₂
                                              cases tyEq with
                                              | false => simp at hconv
                                              | true =>
                                                simp only [↓reduceIte] at hconv
                                                obtain ⟨T₁', ht₁'_rep, hr₁_T₁'⟩ := ih.inferVal hs4 hΓ hr₁ ⟨T₁, ht₁'⟩ hi₁
                                                obtain ⟨T₂', ht₂'_rep, hr₂_T₂'⟩ := ih.inferVal hs5 hΓ hr₂ ⟨T₂, ht₂'⟩ hi₂
                                                obtain ⟨rT₁, hrT₁, hdefT₁⟩ := ih.whnf hs6 hΓ ht₁'_rep ⟨_, hr₁_T₁'.regular.choose_spec⟩ hwt₁
                                                cases hrT₁ with | @neutral _ _ _ sp' hhd hlen _ =>
                                                cases sp' with
                                                | cons _ _ => simp at hlen
                                                | nil =>
                                                dsimp only [applySpine] at hdefT₁
                                                cases hhd with | @ind _ _ ι η _ _ _ rls ps' hs0 is' hlu hls hdls hps hdps _ _ =>
                                                obtain ⟨_, _, hlu', hden⟩ := hkE.getInd hkI
                                                have hpair := Option.some.inj (hlu.symm.trans hlu')
                                                cases hpair
                                                obtain ⟨hs0', hc0, hstStruct⟩ := KInductive.isStructure_sound hden hst_b
                                                have hcs0 : 0 < kI.ctors.size := by rw [hden.ctorsSize]; exact hs0'
                                                have hc0' : 0 < kI.ctors[0].size := by rw [hden.ctorsRow ⟨0, hs0'⟩]; exact hc0
                                                simp only [Array.getElem?_eq_getElem hcs0, Option.bind_some,
                                                  Array.getElem?_eq_getElem hc0'] at hconv
                                                have ⟨_, hT₁'_sort⟩ := hr₁_T₁'.regular
                                                have hr₁_ind0 : E[Γ] ⊢ r₁ : .ind η ⟨0, hs0⟩ (fun j => ⟦rls j⟧) ps' is' :=
                                                  (TypeEq.ofDefEq (hdefT₁ _ hT₁'_sort)).conv hr₁_T₁'
                                                have his_eq : is' = hstStruct.indices := funext hstStruct.no_indices.elim
                                                rw [his_eq] at hr₁_ind0
                                                have hni0 : ι.nindices ⟨0, hs0⟩ = 0 := by
                                                  by_contra hne
                                                  exact hstStruct.no_indices.elim ⟨0, Nat.pos_of_ne_zero hne⟩
                                                have hindRep : Val.Rep E Γ (.neutral (.ind pos 0 fls vps #[]) [])
                                                    (.ind η ⟨0, hs0⟩ (fun j => ⟦rls j⟧) ps' hstStruct.indices) :=
                                                  .neutral (sp' := []) (.ind hs0 hlu hls hdls hps hdps (by simp [hni0])
                                                    (fun i => hstStruct.no_indices.elim i)) rfl (fun _ hi => absurd hi (by simp))
                                                have ⟨_, hind_sort⟩ := hr₁_ind0.regular
                                                have ⟨_, hT₂'_sort⟩ := hr₂_T₂'.regular
                                                have hT12 := ih.conv hs7 hΓ hindRep ht₂'_rep hind_sort hT₂'_sort hct₂
                                                have hr₂_ind0 : E[Γ] ⊢ r₂ : .ind η ⟨0, hs0⟩ (fun j => ⟦rls j⟧) ps' hstStruct.indices :=
                                                  (TypeEq.ofDefEq hT12.symm).conv hr₂_T₂'
                                                have hB := hE.inductiveWF η
                                                have ⟨ps₁', _, hps₁', _, _⟩ := Defeq.ind_inv hind_sort
                                                have hpsu : ∀ p, E[Γ] ⊢ ps' p : (E.get η).block.paramType (fun j => ⟦rls j⟧) ps' p :=
                                                  fun p => hB.paramType_conv p hps₁'
                                                have hcden := hden.ctors ⟨0, hs0⟩ ⟨0, hc0⟩
                                                have hfds_eq : ∀ f : Fin (ι.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).nfields,
                                                    E[Γ] ⊢ hstStruct.projTerm η (fun j => ⟦rls j⟧) ps' f r₁ ≡
                                                      hstStruct.projTerm η (fun j => ⟦rls j⟧) ps' f r₂ :
                                                      ((((E.get η).block.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).ordinary f).type.instL fun j => ⟦rls j⟧).subst
                                                        (Fin.append ps' fun prev : Fin f.val =>
                                                          hstStruct.projTerm η (fun j => ⟦rls j⟧) ps' (prev.castLE f.isLt.le) r₁) := by
                                                  split at hconv
                                                  · rename_i hemp
                                                    simp only [Array.isEmpty_iff_size_eq_zero, hcden.ordinarySize] at hemp
                                                    intro f; exact absurd f.isLt (by omega)
                                                  · split at hconv; swap; simp at hconv
                                                    obtain ⟨_, _, hprojsConv⟩ :=
                                                      all2ArrStore_eq_true hs8 (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hconv
                                                    intro f
                                                    have hp1 := hstStruct.projTerm_hasType hB f hΓ hpsu hr₁_ind0
                                                    have hp2 := hstStruct.projTerm_hasType hB f hΓ hpsu hr₂_ind0
                                                    have hrep1 : Val.Rep E Γ (.neutral (.structProj pos 0 f.val fls vps w₁) [])
                                                        (hstStruct.projTerm η (fun j => ⟦rls j⟧) ps' f r₁) :=
                                                      .neutral (sp' := [])
                                                        (.structProj hs0 hstStruct f.isLt hlu hls hdls hps hdps hr₁)
                                                        rfl (fun _ hi => absurd hi (by simp))
                                                    have hrep2 : Val.Rep E Γ (.neutral (.structProj pos 0 f.val fls vps w₂) [])
                                                        (hstStruct.projTerm η (fun j => ⟦rls j⟧) ps' f r₂) :=
                                                      .neutral (sp' := [])
                                                        (.structProj hs0 hstStruct f.isLt hlu hls hdls hps hdps hr₂)
                                                        rfl (fun _ hi => absurd hi (by simp))
                                                    have hflt : f.val < (kI.ctors[0][0]).ordinary.size := by rw [hcden.ordinarySize]; exact f.isLt
                                                    obtain ⟨sa, _, hsa, _, hcf⟩ := hprojsConv f.val (by simp [hflt]) (by simp [hflt])
                                                    simp only [Array.getElem_ofFn] at hcf
                                                    have hpeq := ih.conv hsa hΓ hrep1 hrep2 hp1 hp2 hcf
                                                    rwa [hstStruct.projType_eq] at hpeq
                                                have hreb₁ := hstStruct.rebuildTerm_hasType hB hstStruct.indices hΓ hpsu hr₁_ind0
                                                have hreb₂ := hstStruct.rebuildTerm_hasType hB hstStruct.indices hΓ hpsu hr₂_ind0
                                                have heta₁ := Defeq.etaStruct hstStruct hpsu hr₁_ind0 hreb₁
                                                have heta₂ := Defeq.etaStruct hstStruct hpsu hr₂_ind0 hreb₂
                                                have hrebEq : E[Γ] ⊢ hstStruct.rebuildTerm η (fun j => ⟦rls j⟧) ps' r₁ ≡
                                                    hstStruct.rebuildTerm η (fun j => ⟦rls j⟧) ps' r₂ :
                                                    .ind η ⟨0, hs0⟩ (fun j => ⟦rls j⟧) ps' hstStruct.indices := by
                                                  have hctor := Defeq.ctorDF
                                                    (recFds₁ := hstStruct.recursive) (recFds₂ := hstStruct.recursive)
                                                    (recFieldLevels := hstStruct.no_recursive.elim)
                                                    hpsu hfds_eq hstStruct.no_recursive.elim
                                                    (fun f => hB.ordinaryFieldExpr_congr _ _ f hpsu (fun g _ => hfds_eq g))
                                                    hstStruct.no_recursive.elim
                                                    (Defeq.indDF hpsu hstStruct.no_indices.elim)
                                                  have hindEq : ((E.get η).block.ctors ⟨0, hs0⟩ ⟨0, hc0⟩).targetIndex
                                                      (fun j => ⟦rls j⟧) ps' (hstStruct.projTerm η (fun j => ⟦rls j⟧) ps' · r₁) =
                                                      hstStruct.indices := funext hstStruct.no_indices.elim
                                                  rwa [hindEq] at hctor
                                                exact Defeq.retype hE hΓ (heta₁.symm.trans (hrebEq.trans heta₂)) ht₁'
                                          · simp only [Bool.not_eq_true] at hst_b; simp [hst_b] at hconv
                                        | _ => simp at hconv
                                    · simp only [Bool.not_eq_true] at hs0_b; simp [hs0_b] at hconv
                                  | _ => simp at hconv
                              | _ => simp at hconv
                        split at hconv
                        · split at hconv; swap; · simp at hconv
                          cases hr₁ with | @neutral _ _ _ sp1 hhd1 hlen1 _ =>
                          cases sp1 with | cons _ _ => simp at hlen1 | nil =>
                          cases hhd1 with | natLit hluN =>
                          exact ih.conv hs4 hΓ (natLitExpand1_rep hluN _) hr₂ ht₁' ht₂' hconv
                        · split at hconv; swap; · simp at hconv
                          cases hr₂ with | @neutral _ _ _ sp2 hhd2 hlen2 _ =>
                          cases sp2 with | cons _ _ => simp at hlen2 | nil =>
                          cases hhd2 with | natLit hluN =>
                          exact ih.conv hs4 hΓ hr₁ (natLitExpand1_rep hluN _) ht₁' ht₂' hconv
                        · simp at hconv
                        · cases hr₁ with | @neutral _ spA₁ _ sp1' hhd1 hlen1 hsp1 =>
                          cases hhd1 with | strLit hN hL hC hON hOL =>
                          cases hev : evalM kE ka ℓ fuel (KStrPos.expand _ _) (VEnv.mk #[] []) st4 with
                          | none => rw [hev] at hconv; cases hconv
                          | some q1 =>
                            rw [hev] at hconv; dsimp only at hconv
                            have hs5 := ih.eval_inv hs4 hev
                            obtain ⟨re, hre, hdefe⟩ := ih.eval hs4 hΓ
                              (KStrPos.expand_denotes (E := E) (ℓ := 0) (k := 0) hN hL hC hON hOL _)
                              (EnvRep.of_nil (rls := Fin.elim0) rfl (fun j => j.elim0)) hev
                            cases hfold : foldrSpineMStore (applyM kE ka ℓ fuel) q1.1 _ q1.2 with
                            | none => rw [hfold] at hconv; cases hconv
                            | some q2 =>
                              rw [hfold] at hconv; dsimp only at hconv
                              obtain ⟨hs6, r₁', hr₁', hdefr₁'⟩ :=
                                foldrSpineM_apply_sound hE ih hs5 hΓ hre hlen1 hsp1 hfold
                              have h1 := applySpine_head_defeq hE hΓ (fun {Th'} h => by
                                have h1 := hdefe _ (by rw [strLit_instL_subst_eq]; exact h)
                                rwa [strLit_instL_subst_eq] at h1) ht₁'
                              have he₁' := h1.trans (hdefr₁' T₁ h1.right)
                              exact he₁'.trans (ih.conv hs6 hΓ hr₁' hr₂ he₁'.right ht₂' hconv)
                        · cases hr₂ with | @neutral _ spA₂ _ sp2' hhd2 hlen2 hsp2 =>
                          cases hhd2 with | strLit hN hL hC hON hOL =>
                          cases hev : evalM kE ka ℓ fuel (KStrPos.expand _ _) (VEnv.mk #[] []) st4 with
                          | none => rw [hev] at hconv; cases hconv
                          | some q1 =>
                            rw [hev] at hconv; dsimp only at hconv
                            have hs5 := ih.eval_inv hs4 hev
                            obtain ⟨re, hre, hdefe⟩ := ih.eval hs4 hΓ
                              (KStrPos.expand_denotes (E := E) (ℓ := 0) (k := 0) hN hL hC hON hOL _)
                              (EnvRep.of_nil (rls := Fin.elim0) rfl (fun j => j.elim0)) hev
                            cases hfold : foldrSpineMStore (applyM kE ka ℓ fuel) q1.1 _ q1.2 with
                            | none => rw [hfold] at hconv; cases hconv
                            | some q2 =>
                              rw [hfold] at hconv; dsimp only at hconv
                              obtain ⟨hs6, r₂', hr₂', hdefr₂'⟩ :=
                                foldrSpineM_apply_sound hE ih hs5 hΓ hre hlen2 hsp2 hfold
                              have h1 := applySpine_head_defeq hE hΓ (fun {Th'} h => by
                                have h1 := hdefe _ (by rw [strLit_instL_subst_eq]; exact h)
                                rwa [strLit_instL_subst_eq] at h1) ht₂'
                              have he₂' := h1.trans (hdefr₂' T₂ h1.right)
                              have hc := ih.conv hs6 hΓ hr₁ hr₂' ht₁' he₂'.right hconv
                              exact hc.trans (Defeq.retype hE hΓ he₂'.symm hc.right)
                        · exact hstructEta hconv

          match hw₁_c : w₁, hw₂_c : w₂ with
          | .sort l₁, .sort l₂ =>
            subst hw₁_c hw₂_c
            simp only [Prod.mk.injEq] at hconv
            cases hr₁ with | sort hl₁ =>
            cases hr₂ with | sort hl₂ =>
            have heq := kLevelEq_sound hconv.1 hl₁ hl₂
            rw [← heq]; exact ht₁'
          | .pi d₁ ρ₁ b₁, .pi d₂ ρ₂ b₂ =>
            subst hw₁_c hw₂_c; dsimp only at hconv
            cases hr₁ with | pi hρ₁ hd₁ hb₁ =>
            cases hr₂ with | pi hρ₂ hd₂ hb₂ =>
            cases hevd₁ : evalM kE ka ℓ fuel d₁ ρ₁ st2 with
            | none => rw [hevd₁] at hconv; cases hconv
            | some q1 =>
              rw [hevd₁] at hconv; dsimp only at hconv
              obtain ⟨vd₁, st3⟩ := q1
              have hs3 := ih.eval_inv hs2 hevd₁
              cases hevd₂ : evalM kE ka ℓ fuel d₂ ρ₂ st3 with
              | none => rw [hevd₂] at hconv; cases hconv
              | some q2 =>
                rw [hevd₂] at hconv; dsimp only at hconv
                obtain ⟨vd₂, st4⟩ := q2
                have hs4 := ih.eval_inv hs3 hevd₂
                cases hcd : convM kE ka ℓ fuel n vd₁ vd₂ st4 with
                | mk domOk st5 =>
                  rw [hcd] at hconv; dsimp only at hconv
                  have hs5 := ih.conv_inv hs4 hcd
                  cases domOk with
                  | false => simp at hconv
                  | true =>
                    simp only [↓reduceIte] at hconv
                    cases hevb₁ : evalM kE ka ℓ fuel b₁ (ρ₁.push (.neutral (.var n vd₁) [])) st5 with
                    | none => rw [hevb₁] at hconv; cases hconv
                    | some q3 =>
                      rw [hevb₁] at hconv; dsimp only at hconv
                      obtain ⟨vb₁, st6⟩ := q3
                      have hs6 := ih.eval_inv hs5 hevb₁
                      cases hevb₂ : evalM kE ka ℓ fuel b₂ (ρ₂.push (.neutral (.var n vd₁) [])) st6 with
                      | none => rw [hevb₂] at hconv; cases hconv
                      | some q4 =>
                        rw [hevb₂] at hconv; dsimp only at hconv
                        obtain ⟨vb₂, st7⟩ := q4
                        have hs7 := ih.eval_inv hs6 hevb₂
                        have ⟨u₁, v₁, hD₁, hB₁, hT₁⟩ := Defeq.forallE_ty_inv ht₁'
                        have ⟨u₂, v₂, hD₂, hB₂, _⟩ := Defeq.forallE_ty_inv ht₂'
                        obtain ⟨rD₁, hrD₁, hdefD₁⟩ := ih.eval hs2 hΓ hd₁ hρ₁ hevd₁
                        obtain ⟨rD₂, hrD₂, hdefD₂⟩ := ih.eval hs3 hΓ hd₂ hρ₂ hevd₂
                        exact hpi_comb hD₁ hB₁ hT₁ hrD₁ (hdefD₁ _ hD₁) hrD₂ hD₂ hB₂ (hdefD₂ _ hD₂) hs4 hcd
                          (fun hΓ' =>
                            let ⟨rB₁, hrB₁, hdefB₁⟩ := ih.eval hs5 hΓ' hb₁ (envRep_lift_var hρ₁ hrD₁ (.ofDefEq (hdefD₁ _ hD₁))) hevb₁
                            ⟨rB₁, hrB₁, hdefB₁ _ hB₁⟩)
                          (fun hΓ' hD12 =>
                            let ⟨rB₂, hrB₂, hdefB₂⟩ := ih.eval hs6 hΓ' hb₂ (envRep_lift_var hρ₂ hrD₁ (.ofDefEq (hdefD₁ _ hD₁))) hevb₂
                            ⟨rB₂, hrB₂, hdefB₂ _ (Defeq.snocConv hD12.symm hB₂)⟩)
                          hs7 hconv
          | .pi d₁ ρ₁ b₁, .lamType vd₂ ρ₂ b₂ =>
            subst hw₁_c hw₂_c; dsimp only at hconv
            cases hr₁ with | pi hρ₁ hd₁ hb₁ =>
            cases hr₂ with | lamType hdom₂ hρ₂ hb₂ hty₂ =>
            cases hevd₁ : evalM kE ka ℓ fuel d₁ ρ₁ st2 with
            | none => rw [hevd₁] at hconv; cases hconv
            | some q1 =>
              rw [hevd₁] at hconv; dsimp only at hconv
              obtain ⟨vd₁, st3⟩ := q1
              have hs3 := ih.eval_inv hs2 hevd₁
              cases hcd : convM kE ka ℓ fuel n vd₁ vd₂ st3 with
              | mk domOk st4 =>
                rw [hcd] at hconv; dsimp only at hconv
                have hs4 := ih.conv_inv hs3 hcd
                cases domOk with
                | false => simp at hconv
                | true =>
                  simp only [↓reduceIte] at hconv
                  cases hevb₁ : evalM kE ka ℓ fuel b₁ (ρ₁.push (.neutral (.var n vd₁) [])) st4 with
                  | none => rw [hevb₁] at hconv; cases hconv
                  | some q2 =>
                    rw [hevb₁] at hconv; dsimp only at hconv
                    obtain ⟨vb₁, st5⟩ := q2
                    have hs5 := ih.eval_inv hs4 hevb₁
                    cases hinf₂ : inferOnlyM kE ka ℓ fuel (n + 1) b₂ (ρ₂.push (.neutral (.var n vd₁) [])) st5 with
                    | none => rw [hinf₂] at hconv; cases hconv
                    | some q3 =>
                      rw [hinf₂] at hconv; dsimp only at hconv
                      obtain ⟨vb₂, st6⟩ := q3
                      have hs6 := ih.inferOnly_inv hs5 hinf₂
                      have ⟨u₁, v₁, hD₁, hB₁, hT₁⟩ := Defeq.forallE_ty_inv ht₁'
                      have ⟨u₂, v₂, hD₂, hB₂, _⟩ := Defeq.forallE_ty_inv ht₂'
                      obtain ⟨rD₁, hrD₁, hdefD₁⟩ := ih.eval hs2 hΓ hd₁ hρ₁ hevd₁
                      exact hpi_comb hD₁ hB₁ hT₁ hrD₁ (hdefD₁ _ hD₁) hdom₂ hD₂ hB₂ hD₂ hs3 hcd
                        (fun hΓ' =>
                          let ⟨rB₁, hrB₁, hdefB₁⟩ := ih.eval hs4 hΓ' hb₁ (envRep_lift_var hρ₁ hrD₁ (.ofDefEq (hdefD₁ _ hD₁))) hevb₁
                          ⟨rB₁, hrB₁, hdefB₁ _ hB₁⟩)
                        (fun hΓ' hD12 =>
                          have hty₂' := Defeq.snocConv hD12.symm hty₂
                          let ⟨rB₂, hrB₂, hty_rB₂⟩ := ih.inferOnly hs5 hΓ' hb₂ (envRep_lift_var hρ₂ hrD₁ (.ofDefEq (hdefD₁ _ hD₁))) ⟨_, hty₂'⟩ hinf₂
                          ⟨rB₂, hrB₂, typeEq_sort_left hE hΓ' (Defeq.uniqTy hE hΓ' hty₂' hty_rB₂) (Defeq.snocConv hD12.symm hB₂)⟩)
                        hs6 hconv
          | .lamType vd₁ ρ₁ b₁, .pi d₂ ρ₂ b₂ =>
            subst hw₁_c hw₂_c; dsimp only at hconv
            cases hr₁ with | lamType hdom₁ hρ₁ hb₁ hty₁ =>
            cases hr₂ with | pi hρ₂ hd₂ hb₂ =>
            cases hevd₂ : evalM kE ka ℓ fuel d₂ ρ₂ st2 with
            | none => rw [hevd₂] at hconv; cases hconv
            | some q1 =>
              rw [hevd₂] at hconv; dsimp only at hconv
              obtain ⟨vd₂, st3⟩ := q1
              have hs3 := ih.eval_inv hs2 hevd₂
              cases hcd : convM kE ka ℓ fuel n vd₁ vd₂ st3 with
              | mk domOk st4 =>
                rw [hcd] at hconv; dsimp only at hconv
                have hs4 := ih.conv_inv hs3 hcd
                cases domOk with
                | false => simp at hconv
                | true =>
                  simp only [↓reduceIte] at hconv
                  cases hinf₁ : inferOnlyM kE ka ℓ fuel (n + 1) b₁ (ρ₁.push (.neutral (.var n vd₁) [])) st4 with
                  | none => rw [hinf₁] at hconv; cases hconv
                  | some q2 =>
                    rw [hinf₁] at hconv; dsimp only at hconv
                    obtain ⟨vb₁, st5⟩ := q2
                    have hs5 := ih.inferOnly_inv hs4 hinf₁
                    cases hevb₂ : evalM kE ka ℓ fuel b₂ (ρ₂.push (.neutral (.var n vd₁) [])) st5 with
                    | none => rw [hevb₂] at hconv; cases hconv
                    | some q3 =>
                      rw [hevb₂] at hconv; dsimp only at hconv
                      obtain ⟨vb₂, st6⟩ := q3
                      have hs6 := ih.eval_inv hs5 hevb₂
                      have ⟨u₁, v₁, hD₁, hB₁, hT₁⟩ := Defeq.forallE_ty_inv ht₁'
                      have ⟨u₂, v₂, hD₂, hB₂, _⟩ := Defeq.forallE_ty_inv ht₂'
                      obtain ⟨rD₂, hrD₂, hdefD₂⟩ := ih.eval hs2 hΓ hd₂ hρ₂ hevd₂
                      exact hpi_comb hD₁ hB₁ hT₁ hdom₁ hD₁ hrD₂ hD₂ hB₂ (hdefD₂ _ hD₂) hs3 hcd
                        (fun hΓ' =>
                          let ⟨rB₁, hrB₁, hty_rB₁⟩ := ih.inferOnly hs4 hΓ' hb₁ (envRep_lift_var hρ₁ hdom₁ (.ofDefEq hD₁)) ⟨_, hty₁⟩ hinf₁
                          ⟨rB₁, hrB₁, typeEq_sort_left hE hΓ' (Defeq.uniqTy hE hΓ' hty₁ hty_rB₁) hB₁⟩)
                        (fun hΓ' hD12 =>
                          let ⟨rB₂, hrB₂, hdefB₂⟩ := ih.eval hs5 hΓ' hb₂ (envRep_lift_var hρ₂ hdom₁ (.ofDefEq hD₁)) hevb₂
                          ⟨rB₂, hrB₂, hdefB₂ _ (Defeq.snocConv hD12.symm hB₂)⟩)
                        hs6 hconv
          | .lamType vd₁ ρ₁ b₁, .lamType vd₂ ρ₂ b₂ =>
            subst hw₁_c hw₂_c; dsimp only at hconv
            cases hr₁ with | lamType hdom₁ hρ₁ hb₁ hty₁ =>
            cases hr₂ with | lamType hdom₂ hρ₂ hb₂ hty₂ =>
            cases hcd : convM kE ka ℓ fuel n vd₁ vd₂ st2 with
            | mk domOk st3 =>
              rw [hcd] at hconv; dsimp only at hconv
              have hs3 := ih.conv_inv hs2 hcd
              cases domOk with
              | false => simp at hconv
              | true =>
                simp only [↓reduceIte] at hconv
                cases hinf₁ : inferOnlyM kE ka ℓ fuel (n + 1) b₁ (ρ₁.push (.neutral (.var n vd₁) [])) st3 with
                | none => rw [hinf₁] at hconv; cases hconv
                | some q1 =>
                  rw [hinf₁] at hconv; dsimp only at hconv
                  obtain ⟨vb₁, st4⟩ := q1
                  have hs4 := ih.inferOnly_inv hs3 hinf₁
                  cases hinf₂ : inferOnlyM kE ka ℓ fuel (n + 1) b₂ (ρ₂.push (.neutral (.var n vd₁) [])) st4 with
                  | none => rw [hinf₂] at hconv; cases hconv
                  | some q2 =>
                    rw [hinf₂] at hconv; dsimp only at hconv
                    obtain ⟨vb₂, st5⟩ := q2
                    have hs5 := ih.inferOnly_inv hs4 hinf₂
                    have ⟨u₁, v₁, hD₁, hB₁, hT₁⟩ := Defeq.forallE_ty_inv ht₁'
                    have ⟨u₂, v₂, hD₂, hB₂, _⟩ := Defeq.forallE_ty_inv ht₂'
                    exact hpi_comb hD₁ hB₁ hT₁ hdom₁ hD₁ hdom₂ hD₂ hB₂ hD₂ hs2 hcd
                      (fun hΓ' =>
                        let ⟨rB₁, hrB₁, hty_rB₁⟩ := ih.inferOnly hs3 hΓ' hb₁ (envRep_lift_var hρ₁ hdom₁ (.ofDefEq hD₁)) ⟨_, hty₁⟩ hinf₁
                        ⟨rB₁, hrB₁, typeEq_sort_left hE hΓ' (Defeq.uniqTy hE hΓ' hty₁ hty_rB₁) hB₁⟩)
                      (fun hΓ' hD12 =>
                        have hty₂' := Defeq.snocConv hD12.symm hty₂
                        let ⟨rB₂, hrB₂, hty_rB₂⟩ := ih.inferOnly hs4 hΓ' hb₂ (envRep_lift_var hρ₂ hdom₁ (.ofDefEq hD₁)) ⟨_, hty₂'⟩ hinf₂
                        ⟨rB₂, hrB₂, typeEq_sort_left hE hΓ' (Defeq.uniqTy hE hΓ' hty₂' hty_rB₂) (Defeq.snocConv hD12.symm hB₂)⟩)
                      hs5 hconv
          | .lam d₁ ρ₁ b₁, .lam d₂ ρ₂ b₂ =>
            subst hw₁_c hw₂_c; dsimp only at hconv
            cases hpi_c : convProofIrrelM ℓ (inferValM kE ka ℓ fuel n)
                (whnfM kE ka ℓ fuel true n) (convM kE ka ℓ fuel n) (.lam d₁ ρ₁ b₁) (.lam d₂ ρ₂ b₂) st2 with
            | mk piOk st3 =>
              rw [hpi_c] at hconv; dsimp only at hconv
              have hs3 := (convProofIrrelM_pres (ih.inferVal_pres n) (ih.whnf_pres true n) (ih.conv_pres n) _ _).pres _ _ _ hs2 hpi_c
              cases piOk with
              | true => exact hpi hs2 hpi_c
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hconv
                cases hr₁ with | lam hρ₁ hd₁ hb₁ =>
                cases hr₂ with | lam hρ₂ hd₂ hb₂ =>
                cases hevd₁ : evalM kE ka ℓ fuel d₁ ρ₁ st3 with
                | none => rw [hevd₁] at hconv; cases hconv
                | some q1 =>
                  rw [hevd₁] at hconv; dsimp only at hconv
                  obtain ⟨vd₁, st4⟩ := q1
                  have hs4 := ih.eval_inv hs3 hevd₁
                  cases hevd₂ : evalM kE ka ℓ fuel d₂ ρ₂ st4 with
                  | none => rw [hevd₂] at hconv; cases hconv
                  | some q2 =>
                    rw [hevd₂] at hconv; dsimp only at hconv
                    obtain ⟨vd₂, st5⟩ := q2
                    have hs5 := ih.eval_inv hs4 hevd₂
                    cases hcd : convM kE ka ℓ fuel n vd₁ vd₂ st5 with
                    | mk domOk st6 =>
                      rw [hcd] at hconv; dsimp only at hconv
                      have hs6 := ih.conv_inv hs5 hcd
                      cases domOk with
                      | false => simp at hconv
                      | true =>
                        simp only [↓reduceIte] at hconv
                        cases hevb₁ : evalM kE ka ℓ fuel b₁ (ρ₁.push (.neutral (.var n vd₁) [])) st6 with
                        | none => rw [hevb₁] at hconv; cases hconv
                        | some q3 =>
                          rw [hevb₁] at hconv; dsimp only at hconv
                          obtain ⟨vb₁, st7⟩ := q3
                          have hs7 := ih.eval_inv hs6 hevb₁
                          cases hevb₂ : evalM kE ka ℓ fuel b₂ (ρ₂.push (.neutral (.var n vd₁) [])) st7 with
                          | none => rw [hevb₂] at hconv; cases hconv
                          | some q4 =>
                            rw [hevb₂] at hconv; dsimp only at hconv
                            obtain ⟨vb₂, st8⟩ := q4
                            have hs8 := ih.eval_inv hs7 hevb₂
                            have ⟨B₁, hbody₁, hT₁⟩ := Defeq.lam_inv ht₁' hΓ
                            have ⟨B₂, hbody₂, hT₂⟩ := Defeq.lam_inv ht₂' hΓ
                            have ⟨_, hπ₁⟩ := hT₁.right
                            have ⟨_, hπ₂⟩ := hT₂.right
                            have ⟨⟨u₁, hD₁⟩, ⟨v₁, hB₁⟩⟩ := hπ₁.forallE_inv
                            have ⟨⟨u₂, hD₂⟩, _⟩ := hπ₂.forallE_inv
                            obtain ⟨rD₁, hrD₁, hdefD₁⟩ := ih.eval hs3 hΓ hd₁ hρ₁ hevd₁
                            obtain ⟨rD₂, hrD₂, hdefD₂⟩ := ih.eval hs4 hΓ hd₂ hρ₂ hevd₂
                            have heD₁ := hdefD₁ _ hD₁
                            have heD₂ := hdefD₂ _ hD₂
                            have hD12' := ih.conv hs5 hΓ hrD₁ hrD₂ heD₁.right heD₂.right hcd
                            have hD12 : E[Γ] ⊢ _ ≡ _ : .sort u₁ :=
                              heD₁.trans (hD12'.trans (Defeq.retype hE hΓ heD₂.symm hD12'.right))
                            have hΓ' : E[Γ.snoc _] ⊢ ok := hΓ.snoc ⟨u₁, hD₁⟩
                            obtain ⟨rb₁, hrb₁, hdefb₁⟩ := ih.eval hs6 hΓ' hb₁ (envRep_lift_var hρ₁ hrD₁ (.ofDefEq heD₁)) hevb₁
                            obtain ⟨rb₂, hrb₂, hdefb₂⟩ := ih.eval hs7 hΓ' hb₂ (envRep_lift_var hρ₂ hrD₁ (.ofDefEq heD₁)) hevb₂
                            have heb₁ := hdefb₁ B₁ hbody₁
                            have heb₂ := hdefb₂ B₂ (Defeq.snocConv hD12.symm hbody₂)
                            have hcb' := ih.conv hs8 hΓ' hrb₁ hrb₂ heb₁.right heb₂.right hconv
                            have hb12 : E[Γ.snoc _] ⊢ _ ≡ _ : B₁ :=
                              heb₁.trans (hcb'.trans (Defeq.retype hE hΓ' heb₂.symm hcb'.right))
                            exact hT₁.symm.conv (.lamDF hD12 hB₁ (Defeq.snocConv hD12 hB₁) hb12 (Defeq.snocConv hD12 hb12))
          | .lam d₁ ρ₁ b₁, .sort _ | .lam d₁ ρ₁ b₁, .pi _ _ _
          | .lam d₁ ρ₁ b₁, .lamType _ _ _ | .lam d₁ ρ₁ b₁, .neutral _ _ =>
            subst hw₁_c hw₂_c
            exact heta_left rfl hconv
          | .sort _, .lam _ _ _ | .pi _ _ _, .lam _ _ _ | .lamType _ _ _, .lam _ _ _ =>
            subst hw₁_c hw₂_c; dsimp only at hconv
            cases hpi_c : convProofIrrelM ℓ (inferValM kE ka ℓ fuel n)
                (whnfM kE ka ℓ fuel true n) (convM kE ka ℓ fuel n) _ _ st2 with
            | mk piOk st3 =>
              rw [hpi_c] at hconv; dsimp only at hconv
              have hs3 := (convProofIrrelM_pres (ih.inferVal_pres n) (ih.whnf_pres true n) (ih.conv_pres n) _ _).pres _ _ _ hs2 hpi_c
              cases piOk with
              | true => exact hpi hs2 hpi_c
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, getDefInfo] at hconv
                have h21 := ih.conv hs3 hΓ hr₂ hr₁ ht₂' ht₁' hconv
                exact Defeq.retype hE hΓ h21.symm ht₁'
          | .neutral h₁ sp₁, .lam d₂ ρ₂ b₂ =>
            subst hw₁_c hw₂_c; dsimp only at hconv
            cases hpi_c : convProofIrrelM ℓ (inferValM kE ka ℓ fuel n)
                (whnfM kE ka ℓ fuel true n) (convM kE ka ℓ fuel n) (.neutral h₁ sp₁) (.lam d₂ ρ₂ b₂) st2 with
            | mk piOk st3 =>
              rw [hpi_c] at hconv; dsimp only at hconv
              have hs3 := (convProofIrrelM_pres (ih.inferVal_pres n) (ih.whnf_pres true n) (ih.conv_pres n) _ _).pres _ _ _ hs2 hpi_c
              cases piOk with
              | true => exact hpi hs2 hpi_c
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hconv
                cases hdef₁_info : getDefInfo kE (.neutral h₁ sp₁) with
                | some info₁ =>
                  rcases info₁ with ⟨pos₁, fls₁, val₁, ht₁_h, sp₁'⟩
                  rw [hdef₁_info] at hconv; dsimp only at hconv
                  cases hev : evalM kE ka ℓ fuel val₁ (VEnv.mk fls₁ []) st3 with
                  | none => rw [hev] at hconv; cases hconv
                  | some q1 =>
                    rw [hev] at hconv; dsimp only at hconv
                    cases hfold : foldrSpineMStore (applyM kE ka ℓ fuel) q1.1 sp₁' q1.2 with
                    | none => rw [hfold] at hconv; cases hconv
                    | some q2 =>
                      rw [hfold] at hconv; dsimp only at hconv
                      obtain ⟨hs5, r₁', hr₁', he₁'⟩ :=
                        getDefInfo_unfold_sound hE hkE ih hs3 hΓ hr₁ ht₁' hdef₁_info hev hfold
                      exact he₁'.trans (ih.conv hs5 hΓ hr₁' hr₂ he₁'.right ht₂' hconv)
                | none =>
                  rw [hdef₁_info] at hconv; dsimp only at hconv
                  have h21 := ih.conv hs3 hΓ hr₂ hr₁ ht₂' ht₁' hconv
                  exact Defeq.retype hE hΓ h21.symm ht₁'
          | .sort _, .pi _ _ _ | .sort _, .lamType _ _ _ | .sort _, .neutral _ _
          | .pi _ _ _, .sort _ | .pi _ _ _, .neutral _ _
          | .lamType _ _ _, .sort _ | .lamType _ _ _, .neutral _ _
          | .neutral _ _, .sort _ | .neutral _ _, .pi _ _ _
          | .neutral _ _, .lamType _ _ _ | .neutral _ _, .neutral _ _ =>
            subst hw₁_c hw₂_c
            exact hwild hconv

/-! ### Step 7: `quote_step` -/

private theorem quote_array_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {vs : Array Val} {es : Fin m → Expr ζ ℓ n} {ks : Array KExpr}
    {st st' : Store}
    (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hsz : vs.size = m)
    (hrep : ∀ i : Fin m, Val.Rep E Γ (vs[i.val]'(hsz.symm ▸ i.isLt)) (es i))
    (hty : ∀ i : Fin m, ∃ T, E[Γ] ⊢ es i : T)
    (hmap : mapMStore (quoteM kE ka ℓ fuel n) vs st = some (ks, st')) :
    ks.size = m ∧ StoreInv E ℓ st' ∧
      ∃ rs : Fin m → Expr ζ ℓ n,
        (∀ i : Fin m, KExpr.Denotes E ℓ n (ks[i.val]'(by have := (mapMStore_eq_some hst (fun _ _ _ _ hs h => ih.quote_inv hs h) hmap).2.1; omega)) (rs i)) ∧
        ∀ i : Fin m, ∀ T, E[Γ] ⊢ es i : T → E[Γ] ⊢ es i ≡ rs i : T := by
  obtain ⟨hst', hksz, hget⟩ := mapMStore_eq_some hst (fun _ _ _ _ hs h => ih.quote_inv hs h) hmap
  have hsz' : ks.size = m := hksz.trans hsz
  have hall : ∀ i : Fin m,
      ∃ r : Expr ζ ℓ n,
        KExpr.Denotes E ℓ n (ks[i.val]'(hsz'.symm ▸ i.isLt)) r ∧
        ∀ T, E[Γ] ⊢ es i : T → E[Γ] ⊢ es i ≡ r : T := fun i => by
    obtain ⟨sa, _, hsa, _, hq⟩ := hget i.val (hsz.symm ▸ i.isLt) (hsz'.symm ▸ i.isLt)
    exact ih.quote hsa hΓ (hrep i) (hty i) hq
  choose rs hrs hdef using hall
  exact ⟨hsz', hst', rs, hrs, hdef⟩

private theorem foldrSpineM_quote_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {qh ke : KExpr} {h' rh : Expr ζ ℓ n}
    {vsp : List Val} {sp' : List (Expr ζ ℓ n)} {T0 : Expr ζ ℓ n} {st st' : Store}
    (_hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hqh : KExpr.Denotes E ℓ n qh rh)
    (hdefh : ∀ Th, E[Γ] ⊢ h' : Th → E[Γ] ⊢ h' ≡ rh : Th)
    (hlen : vsp.length = sp'.length)
    (hsp : ∀ (i : Nat) (h : i < vsp.length), Val.Rep E Γ vsp[i] (sp'[i]'(hlen ▸ h)))
    (ht0 : E[Γ] ⊢ applySpine h' sp' : T0)
    (hfold : foldrSpineMStore (fun acc a => do
      let qa ← quoteM kE ka ℓ fuel n a
      pure (.app acc qa)) qh vsp st = some (ke, st')) :
    StoreInv E ℓ st' ∧
      ∃ r : Expr ζ ℓ n,
        KExpr.Denotes E ℓ n ke r ∧
        ∀ T, E[Γ] ⊢ applySpine h' sp' : T → E[Γ] ⊢ applySpine h' sp' ≡ r : T := by
  induction vsp generalizing sp' ke T0 st' with
  | nil =>
    cases sp' with
    | nil =>
      simp only [foldrSpineMStore, Option.some.injEq, Prod.mk.injEq] at hfold
      obtain ⟨rfl, rfl⟩ := hfold
      exact ⟨hst, rh, hqh, hdefh⟩
    | cons _ _ => simp at hlen
  | cons va vsp ihsp =>
    cases sp' with
    | nil => simp at hlen
    | cons a sp' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [applySpine_cons] at ht0 ⊢
      have ⟨_, _, hft0, hat0, _⟩ := Defeq.app_inv ht0
      unfold foldrSpineMStore at hfold
      cases hf : foldrSpineMStore (fun acc a => do let qa ← quoteM kE ka ℓ fuel n a; pure (.app acc qa)) qh vsp st with
      | none => rw [hf] at hfold; cases hfold
      | some p =>
        rw [hf] at hfold; dsimp only at hfold
        obtain ⟨qmid, smid⟩ := p
        obtain ⟨qa, s1, hqa, hpure⟩ := storeM_bind_eq_some hfold
        obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hpure
        obtain ⟨hsmid, rmid, hrmid, hdefmid⟩ := ihsp hlen
          (fun i hi => hsp (i + 1) (Nat.succ_lt_succ hi)) hft0 hf
        have hs1 := ih.quote_inv hsmid hqa
        obtain ⟨ra, hra, hdefa⟩ := ih.quote hsmid hΓ (hsp 0 (Nat.zero_lt_succ _)) ⟨_, hat0⟩ hqa
        refine ⟨hs1, .app rmid ra, .app hrmid hra, fun T ht => ?_⟩
        have ⟨_, _, hft, hat, hres⟩ := Defeq.app_inv ht
        have ⟨_, hπ⟩ := hft.regular
        have ⟨⟨_, ht₁⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
        have hmf := hdefmid _ hft
        have hma := hdefa _ hat
        exact hres.symm.conv (.appDF ht₁ ht' hmf hma (ht'.inst_congr hma))

private theorem quote_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (ih : FuelSound kE ka E ℓ fuel) :
    ∀ {d : Nat} {v : Val} {ke : KExpr} {st st' : Store},
      StoreInv E ℓ st →
      quoteM kE ka ℓ (fuel + 1) d v st = some (ke, st') →
      (∀ {Γ : Ctx ζ ℓ 0 d} {e : Expr ζ ℓ d},
        E[Γ] ⊢ ok → Val.Rep E Γ v e → (∃ T, E[Γ] ⊢ e : T) →
        ∃ r : Expr ζ ℓ d, KExpr.Denotes E ℓ d ke r ∧
          ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T) ∧ StoreInv E ℓ st' := by
  intro n v ke st st' hst hq
  have hst' : StoreInv E ℓ st' :=
    (show StorePres (StoreInv E ℓ) (quoteM kE ka ℓ (fuel + 1) n v) by
      cases v <;> (dsimp only [quoteM]; store_pres ih)).pres ke st st' hst hq
  refine ⟨?_, hst'⟩
  intro Γ e hΓ hv ⟨T0, hT0⟩
  unfold quoteM at hq
  cases hv with
  | sort hl =>
    obtain ⟨rfl, _⟩ := storeM_pure_eq_some hq
    exact ⟨.sort ⟦_⟧, .sort hl, fun _ ht => ht⟩
  | lam hρ hdom hbody =>
    obtain ⟨vd, s1, hevd, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨qd, s2, hqd, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨vb, s3, hevb, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨qb, s4, hqb, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨rfl, _⟩ := storeM_pure_eq_some hq
    have hs1 := ih.eval_inv hst hevd
    have hs2 := ih.quote_inv hs1 hqd
    have hs3 := ih.eval_inv hs2 hevb
    have ⟨B0, hbody0, hT0_inv⟩ := Defeq.lam_inv hT0 hΓ
    have ⟨_, hπ0⟩ := hT0_inv.right
    have ⟨⟨u0, hD0⟩, ⟨_, hB0⟩⟩ := hπ0.forallE_inv
    obtain ⟨rD, hrD, hdefD⟩ := ih.eval hst hΓ hdom hρ hevd
    have heD := hdefD _ hD0
    obtain ⟨qD, hqD, hdefqD⟩ := ih.quote hs1 hΓ hrD ⟨_, heD.right⟩ hqd
    have hΓ' : E[Γ.snoc _] ⊢ ok := hΓ.snoc ⟨u0, hD0⟩
    obtain ⟨rB, hrB, hdefB⟩ := ih.eval hs2 hΓ' hbody (envRep_lift_var hρ hrD (.ofDefEq heD)) hevb
    have heB := hdefB _ hbody0
    obtain ⟨qB, hqB, hdefqB⟩ := ih.quote hs3 hΓ' hrB ⟨_, heB.right⟩ hqb
    refine ⟨.lam qD qB, .lam hqD hqB, fun T hT => ?_⟩
    have ⟨B, hbodyT, hT_inv⟩ := Defeq.lam_inv hT hΓ
    have ⟨_, hπ⟩ := hT_inv.right
    have ⟨⟨_, hDT⟩, ⟨_, hBT⟩⟩ := hπ.forallE_inv
    have hD1 := hdefD _ hDT
    have hD2 := hD1.trans (hdefqD _ hD1.right)
    have hB1 := hdefB _ hbodyT
    have hB2 := hB1.trans (hdefqB _ hB1.right)
    exact hT_inv.symm.conv (.lamDF hD2 hBT (Defeq.snocConv hD2 hBT) hB2 (Defeq.snocConv hD2 hB2))
  | pi hρ hdom hbody =>
    obtain ⟨vd, s1, hevd, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨qd, s2, hqd, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨vb, s3, hevb, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨qb, s4, hqb, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨rfl, _⟩ := storeM_pure_eq_some hq
    have hs1 := ih.eval_inv hst hevd
    have hs2 := ih.quote_inv hs1 hqd
    have hs3 := ih.eval_inv hs2 hevb
    have ⟨u0, v0, hD0, hB0, _⟩ := Defeq.forallE_ty_inv hT0
    obtain ⟨rD, hrD, hdefD⟩ := ih.eval hst hΓ hdom hρ hevd
    have heD := hdefD _ hD0
    obtain ⟨qD, hqD, hdefqD⟩ := ih.quote hs1 hΓ hrD ⟨_, heD.right⟩ hqd
    have hΓ' : E[Γ.snoc _] ⊢ ok := hΓ.snoc ⟨u0, hD0⟩
    obtain ⟨rB, hrB, hdefB⟩ := ih.eval hs2 hΓ' hbody (envRep_lift_var hρ hrD (.ofDefEq heD)) hevb
    have heB := hdefB _ hB0
    obtain ⟨qB, hqB, hdefqB⟩ := ih.quote hs3 hΓ' hrB ⟨_, heB.right⟩ hqb
    refine ⟨.forallE qD qB, .forallE hqD hqB, fun T hT => ?_⟩
    have ⟨_, _, hDT, hBT, hT_inv⟩ := Defeq.forallE_ty_inv hT
    have hD1 := hdefD _ hDT
    have hD2 := hD1.trans (hdefqD _ hD1.right)
    have hB1 := hdefB _ hBT
    have hB2 := hB1.trans (hdefqB _ hB1.right)
    exact hT_inv.symm.conv (.forallEDF hD2 hB2 (Defeq.snocConv hD2 hB2))
  | lamType hdom hρ hbody hty =>
    obtain ⟨qd, s1, hqd, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨vb, s2, hinf, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨qb, s3, hqb, hq⟩ := storeM_bind_eq_some hq
    obtain ⟨rfl, _⟩ := storeM_pure_eq_some hq
    have hs1 := ih.quote_inv hst hqd
    have hs2 := ih.inferOnly_inv hs1 hinf
    have ⟨u0, v0, hD0, hB0, _⟩ := Defeq.forallE_ty_inv hT0
    obtain ⟨qD, hqD, hdefqD⟩ := ih.quote hst hΓ hdom ⟨_, hD0⟩ hqd
    have hΓ' : E[Γ.snoc _] ⊢ ok := hΓ.snoc ⟨u0, hD0⟩
    obtain ⟨rB, hrB, hty_rB⟩ := ih.inferOnly hs1 hΓ' hbody (envRep_lift_var hρ hdom (.ofDefEq hD0)) ⟨_, hty⟩ hinf
    have heB := typeEq_sort_left hE hΓ' (Defeq.uniqTy hE hΓ' hty hty_rB) hB0
    obtain ⟨qB, hqB, hdefqB⟩ := ih.quote hs2 hΓ' hrB ⟨_, heB.right⟩ hqb
    refine ⟨.forallE qD qB, .forallE hqD hqB, fun T hT => ?_⟩
    have ⟨_, _, hDT, hBT, hT_inv⟩ := Defeq.forallE_ty_inv hT
    have hD2 := hdefqD _ hDT
    have hB1 := typeEq_sort_left hE hΓ' (Defeq.uniqTy hE hΓ' hty hty_rB) hBT
    have hB2 := hB1.trans (hdefqB _ hB1.right)
    exact hT_inv.symm.conv (.forallEDF hD2 hB2 (Defeq.snocConv hD2 hB2))
  | neutral hhd hlen hsp =>
    dsimp only at hq
    have ⟨Th0, hheadTy0⟩ := applySpine_head_typed hT0
    obtain ⟨qh, sH, hH, hfold⟩ := storeM_bind_eq_some hq
    have hfinish : ∀ {rh : Expr ζ ℓ n},
        StoreInv E ℓ sH →
        KExpr.Denotes E ℓ n qh rh →
        (∀ Th, E[Γ] ⊢ _ : Th → E[Γ] ⊢ _ ≡ rh : Th) →
        ∃ r : Expr ζ ℓ n,
          KExpr.Denotes E ℓ n ke r ∧
          ∀ T, E[Γ] ⊢ applySpine _ _ : T → E[Γ] ⊢ applySpine _ _ ≡ r : T :=
      fun hsH hrh hdefh => (foldrSpineM_quote_sound hE ih hsH hΓ hrh hdefh hlen hsp hT0 hfold).2
    cases hhd with
    | @var lvl hlt _ _ _ _ =>
      simp only [hlt, ↓reduceIte] at hH
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      have hfin : (⟨n - 1 - (n - 1 - lvl), by omega⟩ : Var n) = ⟨lvl, hlt⟩ := Fin.ext (by dsimp; omega)
      exact hfinish hst (hfin ▸ KExpr.Denotes.bvar (by omega)) (fun _ ht => ht)
    | const hlu hls hdls =>
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      exact hfinish hst (.const hlu hls hdls) (fun _ ht => ht)
    | @ind _ _ _ _ _ vps vis _ _ hs _ hlu hls hdls hps hdps his hdis =>
      obtain ⟨qps, s1, hqps, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qis, s2, hqis, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      have ⟨_, _, hps0, his0, _⟩ := Defeq.ind_inv hheadTy0
      obtain ⟨hqpsSz, hs1, rps, hrps, hdefps⟩ := quote_array_sound ih hst hΓ hps hdps (fun p => ⟨_, (hps0 p).right⟩) hqps
      obtain ⟨hqisSz, hs2, ris, hris, hdefis⟩ := quote_array_sound ih hs1 hΓ his hdis (fun i => ⟨_, (his0 i).right⟩) hqis
      refine hfinish hs2 (.ind hs hlu hls hdls hqpsSz hrps hqisSz hris) (fun Th hTh => ?_)
      have ⟨ps₁, is₁, hps₁, his₁, hTh_inv⟩ := Defeq.ind_inv hTh
      have hps₂ := fun p => (hps₁ p).trans (hdefps p _ (hps₁ p).right)
      have his₂ := fun i => (his₁ i).trans (hdefis i _ (his₁ i).right)
      exact hTh_inv.symm.conv ((Defeq.indDF hps₁ his₁).symm.trans (Defeq.indDF hps₂ his₂))
    | @ctor _ _ _ ι η _ vps vfds vrecFds _ _ hs hc _ _ hlu hls hdls hps hdps hfds hdfds hrec hdrec =>
      obtain ⟨qps, s1, hqps, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qfds, s2, hqfds, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qrec, s3, hqrec, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      have ⟨_, _, _, hps0, hfds0, hrec0, _, _⟩ := Defeq.ctor_inv hheadTy0
      obtain ⟨hqpsSz, hs1, rps, hrps, hdefps⟩ := quote_array_sound ih hst hΓ hps hdps (fun p => ⟨_, (hps0 p).right⟩) hqps
      obtain ⟨hqfdsSz, hs2, rfds, hrfds, hdeffds⟩ := quote_array_sound ih hs1 hΓ hfds hdfds (fun f => ⟨_, (hfds0 f).right⟩) hqfds
      obtain ⟨hqrecSz, hs3, rrec, hrrec, hdefrec⟩ := quote_array_sound ih hs2 hΓ hrec hdrec (fun f => ⟨_, (hrec0 f).right⟩) hqrec
      refine hfinish hs3 (.ctor hs hc hlu hls hdls hqpsSz hrps hqfdsSz hrfds hqrecSz hrrec) (fun Th hTh => ?_)
      have hB := hE.inductiveWF η
      have ⟨ps₁, fds₁, rec₁, hps₁, hfds₁, hrec₁, _, hTh_inv⟩ := Defeq.ctor_inv hTh
      have hps₂ := fun p => (hps₁ p).trans (hdefps p _ (hps₁ p).right)
      have hfds₂ := fun f => (hfds₁ f).trans (hdeffds f _ (hfds₁ f).right)
      have hrec₂ := fun f => (hrec₁ f).trans (hdefrec f _ (hrec₁ f).right)
      have hleft := Defeq.ctorDF hps₁ hfds₁ hrec₁
        (fun f => hB.ordinaryFieldExpr_congr _ _ f hps₁ (fun g _ => hfds₁ g))
        (fun f => (hB.recursiveFieldExpr_congr _ _ f hps₁ hfds₁).choose_spec)
        (Defeq.indDF hps₁ fun i => hB.targetIndex_congr _ _ i hps₁ hfds₁)
      have hright := Defeq.ctorDF hps₂ hfds₂ hrec₂
        (fun f => hB.ordinaryFieldExpr_congr _ _ f hps₂ (fun g _ => hfds₂ g))
        (fun f => (hB.recursiveFieldExpr_congr _ _ f hps₂ hfds₂).choose_spec)
        (Defeq.indDF hps₂ fun i => hB.targetIndex_congr _ _ i hps₂ hfds₂)
      exact hTh_inv.symm.conv (hleft.symm.trans hright)
    | @recr _ _ ι η _ _ _ vps vms vmins vis vmaj _ _ _ ms' mins' _ _
        hlu hs hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj =>
      obtain ⟨qps, s1, hqps, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qms, s2, hqms, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qmins, s3, hqmins, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qis, s4, hqis, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qmaj, s5, hqmaj, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      have ⟨_, _, _, _, _, _, hps0, hms0, hmins0, his0, hmaj0, _, _⟩ := Defeq.recr_inv hheadTy0
      obtain ⟨hqpsSz, hs1, rps, hrps, hdefps⟩ := quote_array_sound ih hst hΓ hps hdps (fun p => ⟨_, (hps0 p).right⟩) hqps
      obtain ⟨hs2, hqmsSz, hqmsGet⟩ := mapMStore_eq_some hs1 (fun _ _ _ _ hi hf => ih.quote_inv hi hf) hqms
      obtain ⟨hs3, hqminsSz, hqminsGet⟩ := mapMStore_eq_some hs2 (fun _ _ _ _ hi hf => ih.quote_inv hi hf) hqmins
      obtain ⟨hqisSz, hs4, ris, hris, hdefis⟩ := quote_array_sound ih hs3 hΓ his hdis (fun i => ⟨_, (his0 i).right⟩) hqis
      have hs5 := ih.quote_inv hs4 hqmaj
      obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.quote hs4 hΓ hdmaj ⟨_, hmaj0.right⟩ hqmaj
      have hms_all : ∀ t : ι.SortIdx,
          ∃ r, KExpr.Denotes E ℓ n (qms[ι.motiveIdx t]'(by have := ι.motiveIdx_lt t; omega)) r ∧
            ∀ T, E[Γ] ⊢ ms' t : T → E[Γ] ⊢ ms' t ≡ r : T := fun t => by
        obtain ⟨sa, _, hsa, _, hqm⟩ :=
          hqmsGet (ι.motiveIdx t) (by have := ι.motiveIdx_lt t; omega) (by have := ι.motiveIdx_lt t; omega)
        exact ih.quote hsa hΓ (hdms t) ⟨_, (hms0 t).right⟩ hqm
      choose rms hrms hdefms using hms_all
      have hmins_all : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
          ∃ r, KExpr.Denotes E ℓ n (qmins[ι.minorIdx t c]'(by have := ι.minorIdx_lt t c; omega)) r ∧
            ∀ T, E[Γ] ⊢ mins' t c : T → E[Γ] ⊢ mins' t c ≡ r : T := fun t c => by
        obtain ⟨sa, _, hsa, _, hqm⟩ :=
          hqminsGet (ι.minorIdx t c) (by have := ι.minorIdx_lt t c; omega) (by have := ι.minorIdx_lt t c; omega)
        exact ih.quote hsa hΓ (hdmins t c) ⟨_, (hmins0 t c).right⟩ hqm
      choose rmins hrmins hdefmins using hmins_all
      refine hfinish hs5 (.recr hlu hs hls hdls hdl hqpsSz hrps (hqmsSz.trans hms) hrms
          (hqminsSz.trans hmins) hrmins hqisSz hris hrmaj) (fun Th hTh => ?_)
      have hB := hE.inductiveWF η
      have ⟨ps₁, ms₁, mins₁, is₁, maj₁, hallowed, hps₁, hms₁, hmins₁, his₁, hmaj₁, hres₁, hTh_inv⟩ :=
        Defeq.recr_inv hTh
      have hps₂ := fun p => (hps₁ p).trans (hdefps p _ (hps₁ p).right)
      have hms₂ := fun t => (hms₁ t).trans (hdefms t _ (hms₁ t).right)
      have hmins₂ := fun t c => (hmins₁ t c).trans (hdefmins t c _ (hmins₁ t c).right)
      have his₂ := fun i => (his₁ i).trans (hdefis i _ (his₁ i).right)
      have hmaj₂ := hmaj₁.trans (hdefmaj _ hmaj₁.right)
      have hres₂ := hB.motiveResult_congr _ hΓ hps₂ (hms₂ _) his₂ hmaj₂
      exact hTh_inv.symm.conv
        ((Defeq.recrDF hallowed hps₁ hms₁ hmins₁ his₁ hmaj₁ hres₁).symm.trans
          (Defeq.recrDF hallowed hps₂ hms₂ hmins₂ his₂ hmaj₂ hres₂))
    | @structProj _ s _ ι η hs c hstStruct hf _ vps vmaj _ _ _ hlu hls hdls hps hdps hdmaj =>
      obtain ⟨kI, hkI, hden⟩ := hkE.getInd_of_lookup hlu
      simp only [hkI] at hH
      obtain ⟨qps, s1, hqps, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qmaj, s2, hqmaj, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      have hsz_s : s = 0 := congrArg Fin.val (hstStruct.sort_unique ⟨0, by omega⟩).symm
      subst hsz_s
      have hnc : 0 < ι.nctors ⟨0, hs⟩ := Nat.lt_of_le_of_lt (Nat.zero_le c.val) c.isLt
      have hc0 : c = ⟨0, hnc⟩ := (hstStruct.ctor_unique ⟨0, hnc⟩).symm
      subst hc0
      rw [hstStruct.projTerm_eq_recr] at hheadTy0
      have ⟨_, _, _, _, _, _, hps0, _, _, _, hmaj0, _, _⟩ := Defeq.recr_inv hheadTy0
      obtain ⟨hqpsSz, hs1, rps, hrps, hdefps⟩ := quote_array_sound ih hst hΓ hps hdps (fun p => ⟨_, (hps0 p).right⟩) hqps
      have hs2 := ih.quote_inv hs1 hqmaj
      obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.quote hs1 hΓ hdmaj ⟨_, hmaj0.right⟩ hqmaj
      refine hfinish hs2 (kQuoteStructProj_denotes hlu hden hstStruct hls hdls hqpsSz hrps ⟨_, hf⟩ hrmaj) (fun Th hTh => ?_)
      rw [hstStruct.projTerm_eq_recr] at hTh
      have ⟨ps₁, _, _, is₁, maj₁, _, hps₁, _, _, _, hmaj₁, _, _⟩ := Defeq.recr_inv hTh
      have hps₂ := fun p => (hps₁ p).trans (hdefps p _ (hps₁ p).right)
      have hind : is₁ = hstStruct.indices := funext hstStruct.no_indices.elim
      rw [Inductive.sortType_inl, hind] at hmaj₁
      have hmaj₂ := hmaj₁.trans (hdefmaj _ hmaj₁.right)
      have hleft := hstStruct.projTerm_congr (hE.inductiveWF η) ⟨_, hf⟩ hps₁ hmaj₁
      have hright := hstStruct.projTerm_congr (hE.inductiveWF η) ⟨_, hf⟩ hps₂ hmaj₂
      rw [← hstStruct.projTerm_eq_recr] at hTh
      exact Defeq.retype hE hΓ (hleft.symm.trans hright) hTh
    | @quot _ _ _ _ vα vr _ _ hlu hl hα hr =>
      obtain ⟨qα, s1, hqα, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qr, s2, hqr, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      have hs1 := ih.quote_inv hst hqα
      have hs2 := ih.quote_inv hs1 hqr
      have ⟨hα0, hr0⟩ := Defeq.quot_formation_inv hheadTy0
      obtain ⟨rα, hrα, hdefα⟩ := ih.quote hst hΓ hα ⟨_, hα0⟩ hqα
      obtain ⟨rr, hrr, hdefr⟩ := ih.quote hs1 hΓ hr ⟨_, hr0⟩ hqr
      refine hfinish hs2 (.quot hlu hl hrα hrr) (fun Th hTh => ?_)
      have ⟨hαt, hrt⟩ := Defeq.quot_formation_inv hTh
      exact hTh.quot_inv.symm.conv (.quotDF (hdefα _ hαt) (hdefr _ hrt))
    | @quotMk _ _ _ _ vα vr va _ _ _ hlu hl hα hr ha =>
      obtain ⟨qα, s1, hqα, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qr, s2, hqr, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qa, s3, hqa, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      have hs1 := ih.quote_inv hst hqα
      have hs2 := ih.quote_inv hs1 hqr
      have hs3 := ih.quote_inv hs2 hqa
      have ⟨_, _, _, hα0, hr0, ha0, _⟩ := Defeq.quotMk_prem hheadTy0
      obtain ⟨rα, hrα, hdefα⟩ := ih.quote hst hΓ hα ⟨_, hα0.right⟩ hqα
      obtain ⟨rr, hrr, hdefr⟩ := ih.quote hs1 hΓ hr ⟨_, hr0.right⟩ hqr
      obtain ⟨ra, hra, hdefa⟩ := ih.quote hs2 hΓ ha ⟨_, ha0.right⟩ hqa
      refine hfinish hs3 (.quotMk hlu hl hrα hrr hra) (fun Th hTh => ?_)
      have ⟨_, _, _, hα₁, hr₁, ha₁, hTh_inv⟩ := Defeq.quotMk_prem hTh
      have hα₂ := hα₁.trans (hdefα _ hα₁.right)
      have hr₂ := hr₁.trans (hdefr _ hr₁.right)
      have ha₂ := ha₁.trans (hdefa _ ha₁.right)
      exact hTh_inv.symm.conv ((Defeq.quotMkDF hα₁ hr₁ ha₁).symm.trans (Defeq.quotMkDF hα₂ hr₂ ha₂))
    | @quotLift _ _ _ _ _ _ vα vr vβ vf vh va _ _ _ _ _ _
        hlu hl₁ hl₂ hα hr hβ hf hh ha =>
      obtain ⟨qα, s1, hqα, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qr, s2, hqr, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qβ, s3, hqβ, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qf, s4, hqf, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qh', s5, hqh', hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qa, s6, hqa, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      have hs1 := ih.quote_inv hst hqα
      have hs2 := ih.quote_inv hs1 hqr
      have hs3 := ih.quote_inv hs2 hqβ
      have hs4 := ih.quote_inv hs3 hqf
      have hs5 := ih.quote_inv hs4 hqh'
      have hs6 := ih.quote_inv hs5 hqa
      have ⟨_, _, _, _, _, _, hα0, hr0, hβ0, hf0, hh0, ha0, _⟩ := Defeq.quotLift_prem hheadTy0
      obtain ⟨rα, hrα, hdefα⟩ := ih.quote hst hΓ hα ⟨_, hα0.right⟩ hqα
      obtain ⟨rr, hrr, hdefr⟩ := ih.quote hs1 hΓ hr ⟨_, hr0.right⟩ hqr
      obtain ⟨rβ, hrβ, hdefβ⟩ := ih.quote hs2 hΓ hβ ⟨_, hβ0.right⟩ hqβ
      obtain ⟨rf, hrf, hdeff⟩ := ih.quote hs3 hΓ hf ⟨_, hf0.right⟩ hqf
      obtain ⟨rh', hrh', hdefh'⟩ := ih.quote hs4 hΓ hh ⟨_, hh0.right⟩ hqh'
      obtain ⟨ra, hra, hdefa⟩ := ih.quote hs5 hΓ ha ⟨_, ha0.right⟩ hqa
      refine hfinish hs6 (.quotLift hlu hl₁ hl₂ hrα hrr hrβ hrf hrh' hra) (fun Th hTh => ?_)
      have ⟨_, _, _, _, _, _, hα₁, hr₁, hβ₁, hf₁, hh₁, ha₁, hTh_inv⟩ := Defeq.quotLift_prem hTh
      have hα₂ := hα₁.trans (hdefα _ hα₁.right)
      have hr₂ := hr₁.trans (hdefr _ hr₁.right)
      have hβ₂ := hβ₁.trans (hdefβ _ hβ₁.right)
      have hf₂ := hf₁.trans (hdeff _ hf₁.right)
      have hh₂ := hh₁.trans (hdefh' _ hh₁.right)
      have ha₂ := ha₁.trans (hdefa _ ha₁.right)
      exact hTh_inv.symm.conv
        ((Defeq.quotLiftDF hα₁ hr₁ hβ₁ hf₁ hh₁ ha₁).symm.trans
          (Defeq.quotLiftDF hα₂ hr₂ hβ₂ hf₂ hh₂ ha₂))
    | @quotInd _ _ _ _ vα vr vβ vf va _ _ _ _ _
        hlu hl hα hr hβ hf ha =>
      obtain ⟨qα, s1, hqα, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qr, s2, hqr, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qβ, s3, hqβ, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qf, s4, hqf, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨qa, s5, hqa, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      have hs1 := ih.quote_inv hst hqα
      have hs2 := ih.quote_inv hs1 hqr
      have hs3 := ih.quote_inv hs2 hqβ
      have hs4 := ih.quote_inv hs3 hqf
      have hs5 := ih.quote_inv hs4 hqa
      have ⟨_, _, _, _, _, hα0, hr0, hβ0, hf0, ha0, _, _⟩ := Defeq.quotInd_prem hheadTy0
      obtain ⟨rα, hrα, hdefα⟩ := ih.quote hst hΓ hα ⟨_, hα0.right⟩ hqα
      obtain ⟨rr, hrr, hdefr⟩ := ih.quote hs1 hΓ hr ⟨_, hr0.right⟩ hqr
      obtain ⟨rβ, hrβ, hdefβ⟩ := ih.quote hs2 hΓ hβ ⟨_, hβ0.right⟩ hqβ
      obtain ⟨rf, hrf, hdeff⟩ := ih.quote hs3 hΓ hf ⟨_, hf0.right⟩ hqf
      obtain ⟨ra, hra, hdefa⟩ := ih.quote hs4 hΓ ha ⟨_, ha0.right⟩ hqa
      refine hfinish hs5 (.quotInd hlu hl hrα hrr hrβ hrf hra) (fun Th hTh => ?_)
      have ⟨_, _, _, _, _, hα₁, hr₁, hβ₁, hf₁, ha₁, hres₁, hTh_inv⟩ := Defeq.quotInd_prem hTh
      have hα₂ := hα₁.trans (hdefα _ hα₁.right)
      have hr₂ := hr₁.trans (hdefr _ hr₁.right)
      have hβ₂ := hβ₁.trans (hdefβ _ hβ₁.right)
      have hf₂ := hf₁.trans (hdeff _ hf₁.right)
      have ha₂ := ha₁.trans (hdefa _ ha₁.right)
      have ⟨_, hm⟩ := hβ₁.regular
      have ⟨⟨_, hq'⟩, ⟨_, hp⟩⟩ := hm.forallE_inv
      have hres₂ : E[Γ] ⊢ .app _ _ ≡ .app rβ ra : .prop :=
        .appDF hq' hp hβ₂ ha₂ (hp.inst_congr ha₂)
      exact hTh_inv.symm.conv
        ((Defeq.quotIndDF hα₁ hr₁ hβ₁ hf₁ ha₁ hres₁).symm.trans
          (Defeq.quotIndDF hα₂ hr₂ hβ₂ hf₂ ha₂ hres₂))
    | natLit hlu =>
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      exact hfinish hst (.natLit hlu) (fun _ hTh => hTh)
    | strLit hN hL hC hON hOL =>
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      exact hfinish hst (.strLit hN hL hC hON hOL) (fun _ hTh => hTh)
    | @proj pu p s ι η ηU hs c hi lsP vP psP fieldIdxNat fieldIdx vmaj maj' hluU hlu hfi hOK hdmaj =>
      obtain ⟨qmaj, s1, hqmaj, hH⟩ := storeM_bind_eq_some hH
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hH
      have hs1 := ih.quote_inv hst hqmaj
      have hB := hE.inductiveWF η
      have ⟨ps₁, _, _, is₁, _, _, hps₁, _, _, _, hmaj₁, _, _⟩ := Defeq.recr_inv hheadTy0
      have hpsu : ∀ q, E[Γ] ⊢ psP q : (E.get η).block.paramType lsP psP q := fun q => hB.paramType_conv q hps₁
      have his₁ : is₁ = hi.elim := funext hi.elim
      rw [Inductive.sortType_inl, his₁] at hmaj₁
      have hmajTy0 : E[Γ] ⊢ maj' : .ind η ⟨s, hs⟩ lsP psP hi.elim :=
        (TypeEq.ofDefEq (Defeq.indDF hps₁ hi.elim)).conv hmaj₁.right
      obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.quote hst hΓ hdmaj ⟨_, hmajTy0⟩ hqmaj
      refine hfinish hs1 (.proj (ps' := psP) hs hi hluU hlu hfi hOK hrmaj) (fun Th hTh => ?_)
      have hmeq := hdefmaj _ hmajTy0
      exact Defeq.retype hE hΓ (hOK.congr hE hpsu hmeq) hTh

/-! ### Step 8: `checkTele_sound` and `infer_step` -/

private theorem ctx_entry_instL {ζ : Sigs} {ℓ₁ ℓ₂ a b p : Nat}
    (Δ : Ctx ζ ℓ₁ a b) (ls : Param ℓ₁ → Level ℓ₂) (ha : a ≤ p) (hb : p < b) :
    Ctx.entry (InstLevel.inst ls Δ) ha hb = (Δ.entry ha hb).instL ls := by
  induction Δ with
  | nil => omega
  | @snoc m Δ t ih =>
    change Ctx.entry (Tele.snoc (InstLevel.inst ls Δ) (t.instL ls)) ha hb = _
    simp only [Ctx.entry]
    by_cases hp : p = m
    · subst hp; simp
    · simp only [hp, ↓reduceDIte]
      exact ih (by omega)

private theorem ordinaryTeleAux_entry {ζ : Sigs} {ι : IndSig} {s : Fin ι.nsorts}
    {csig : CtorSig ι.nsorts ι.nnested} (ctor : Ctor ζ ι s csig)
    (count : Nat) (hcount : count ≤ csig.nfields) (j : Nat) (hj : j < count) :
    (ctor.ordinaryTeleAux count hcount).entry (Nat.le_add_right ι.nparams j) (by omega) =
      (ctor.ordinary ⟨j, by omega⟩).type := by
  induction count with
  | zero => omega
  | succ k ih =>
    simp only [Ctor.ordinaryTeleAux, Ctx.entry]
    by_cases hjk : ι.nparams + j = ι.nparams + k
    · have hjeq : j = k := by omega
      subst hjeq
      simp
    · have hne : ι.nparams + j ≠ ι.nparams + k := hjk
      simp only [hne, ↓reduceDIte]
      exact ih (by omega) (by omega)

private theorem envRep_append_prefix {ζ : Sigs} {E : Env ζ} {ℓ n ℓ₀ a m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {fls : Array FLevel} {initVals : List Val} {out : Array Val}
    {rls : Fin ℓ₀ → RawLevel ℓ} {σ₀ : Subst ζ ℓ a n} {rs : Fin m → Expr ζ ℓ n}
    (hinit : EnvRep E Γ (VEnv.mk fls initVals) rls σ₀)
    (houtSz : out.size = m)
    (hrs : ∀ i : Fin m, Val.Rep E Γ (out[i.val]'(houtSz.symm ▸ i.isLt)) (rs i))
    (k : Nat) (hk : k ≤ m) :
    EnvRep E Γ (VEnv.mk fls ((out.extract 0 k).toList.reverse ++ initVals)) rls
      (Fin.append σ₀ fun j : Fin k => rs ⟨j.val, by omega⟩) := by
  cases hinit with | mk hls hdls hvs hdvs =>
  have hextSz : (out.extract 0 k).size = k := by
    simp [houtSz, Nat.min_eq_left hk]
  have hrevLen : (out.extract 0 k).toList.reverse.length = k := by
    simp only [List.length_reverse, Array.length_toList, hextSz]
  refine .mk hls hdls (by simp only [List.length_append, hrevLen, hvs]; omega) fun idx hidx => ?_
  by_cases hlt : idx < k
  · have hleft : ((out.extract 0 k).toList.reverse ++ initVals)[idx]'(by simp only [List.length_append, hrevLen, hvs]; omega) =
        (out.extract 0 k).toList.reverse[idx]'(by omega) :=
      List.getElem_append_left (by omega)
    rw [hleft, List.getElem_reverse]
    simp only [Array.length_toList, hextSz, Array.getElem_toList, Array.getElem_extract, Nat.zero_add]
    have hfin : (⟨a + k - 1 - idx, by omega⟩ : Var (a + k)) =
        Fin.natAdd a ⟨k - 1 - idx, by omega⟩ := Fin.ext (by simp; omega)
    rw [hfin, Fin.append_right]
    exact hrs ⟨k - 1 - idx, by omega⟩
  · have hright : ((out.extract 0 k).toList.reverse ++ initVals)[idx]'(by simp only [List.length_append, hrevLen, hvs]; omega) =
        initVals[idx - k]'(by omega) := by
      have h1 := List.getElem_append_right (as := (out.extract 0 k).toList.reverse) (bs := initVals)
        (i := idx) (h₁ := by omega) (h₂ := by simp only [List.length_append, hrevLen, hvs]; omega)
      simpa only [hrevLen] using h1
    rw [hright]
    have hfin : (⟨a + k - 1 - idx, by omega⟩ : Var (a + k)) =
        Fin.castAdd k ⟨a - 1 - (idx - k), by omega⟩ := Fin.ext (by simp; omega)
    rw [hfin, Fin.append_left]
    exact hdvs (idx - k) (by omega)

private theorem checkTele_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓρ kρ ℓ₀ a m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ρ : VEnv} {lsρ : Fin ℓρ → RawLevel ℓ} {σρ : Subst ζ ℓ kρ n}
    {Δ₀ : Ctx ζ ℓ₀ 0 a} {Δ : Ctx ζ ℓ₀ a (a + m)} {P : Level ℓ₀ → Prop}
    {fls : Array FLevel} {initVals : List Val} {rls : Fin ℓ₀ → RawLevel ℓ} {σ₀ : Subst ζ ℓ a n}
    {tele args : Array KExpr} {out : Array Val} {st st' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hρ : EnvRep E Γ ρ lsρ σρ) (hσρ : EnvTyped E Γ σρ)
    (hℓρ : ℓρ = ℓ) (hlsρ : ∀ j : Fin ℓρ, (⟦lsρ j⟧ : Level ℓ) = Level.param (j.cast hℓρ))
    (hsurjρ : ∃ τ : Ren n kρ, ∀ j : Var n, σρ (τ j) = .var j)
    (hΔ : TeleWF E P Δ₀ Δ)
    (hinit : EnvRep E Γ (VEnv.mk fls initVals) rls σ₀)
    (hσ₀wf : E[Γ] ⊢ σ₀ ⊣ Ctx.instL (fun j => ⟦rls j⟧) Δ₀)
    (htele : KTele.Denotes E ℓ₀ a (a + m) tele Δ)
    (hcheck : checkTeleStore (inferM kE ka ℓ fuel n · ρ) (evalM kE ka ℓ fuel · ρ)
      (evalM kE ka ℓ fuel) (convM kE ka ℓ fuel n) fls initVals tele args st = some (out, st')) :
    StoreInv E ℓ st' ∧ args.size = m ∧ out.size = m ∧
      ∃ (es' : Fin m → Expr ζ ℓρ kρ) (rs : Fin m → Expr ζ ℓ n),
        (∀ i : Fin m, KExpr.Denotes E ℓρ kρ (args[i.val]'(by
          have := (checkTeleStore_eq_some hst
            (fun _ _ _ _ hi hf => ih.infer_inv hi hf)
            (fun _ _ _ _ hi hf => ih.eval_inv hi hf)
            (fun _ _ _ _ _ hi hf => ih.eval_inv hi hf)
            (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hcheck).2.1
          have := htele.size; omega)) (es' i)) ∧
        (∀ i : Fin m, Val.Rep E Γ (out[i.val]'(by
          have := (checkTeleStore_eq_some hst
            (fun _ _ _ _ hi hf => ih.infer_inv hi hf)
            (fun _ _ _ _ hi hf => ih.eval_inv hi hf)
            (fun _ _ _ _ _ hi hf => ih.eval_inv hi hf)
            (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hcheck).2.2.1
          have := htele.size; omega)) (rs i)) ∧
        ∀ i : Fin m,
          E[Γ] ⊢ ((es' i).instL fun j => ⟦lsρ j⟧).subst σρ ≡ rs i :
            ((Δ.entry (Nat.le_add_right a i.val) (by omega)).instL fun j => ⟦rls j⟧).subst
              (Fin.append σ₀ fun prev : Fin i.val =>
                ((es' ⟨prev.val, by omega⟩).instL fun j => ⟦lsρ j⟧).subst σρ) := by
  obtain ⟨hst', hteleArgs, houtTele, hstep⟩ := checkTeleStore_eq_some hst
    (fun _ _ _ _ hi hf => ih.infer_inv hi hf)
    (fun _ _ _ _ hi hf => ih.eval_inv hi hf)
    (fun _ _ _ _ _ hi hf => ih.eval_inv hi hf)
    (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hcheck
  have hteleSz : tele.size = m := by have := htele.size; omega
  have hargsSz : args.size = m := by omega
  have houtSz : out.size = m := by omega
  -- Extract raw inference & evaluation for every slot `i : Fin m`
  have hraw : ∀ i : Fin m,
      ∃ (e' : Expr ζ ℓρ kρ) (r : Expr ζ ℓ n) (Targ : Expr ζ ℓ n) (tArg tExp : Val)
        (s₂ s₃ s₄ : Store),
        StoreInv E ℓ s₂ ∧ StoreInv E ℓ s₃ ∧
        KExpr.Denotes E ℓρ kρ (args[i.val]'(hargsSz.symm ▸ i.isLt)) e' ∧
        Val.Rep E Γ (out[i.val]'(houtSz.symm ▸ i.isLt)) r ∧
        Val.Rep E Γ tArg Targ ∧
        E[Γ] ⊢ (e'.instL fun j => ⟦lsρ j⟧).subst σρ : Targ ∧
        (∀ T, E[Γ] ⊢ (e'.instL fun j => ⟦lsρ j⟧).subst σρ : T →
          E[Γ] ⊢ (e'.instL fun j => ⟦lsρ j⟧).subst σρ ≡ r : T) ∧
        evalM kE ka ℓ fuel (tele[i.val]'(hteleSz.symm ▸ i.isLt))
          (VEnv.mk fls ((out.extract 0 i.val).toList.reverse ++ initVals)) s₂ = some (tExp, s₃) ∧
        convM kE ka ℓ fuel n tArg tExp s₃ = (true, s₄) := by
    intro i
    obtain ⟨tArg, tExp, s₁, s₂, s₃, s₄, s₅, hs₁, hs₂, hs₃, hs₄, _, hinf_i, hevExp_i, hconv_i, hevArg_i⟩ :=
      hstep i.val (hteleSz.symm ▸ i.isLt) (hargsSz.symm ▸ i.isLt) (houtSz.symm ▸ i.isLt)
    obtain ⟨e', Targ, hden_i, htArg_rep, hargTy⟩ := ih.infer hs₁ hΓ hρ hσρ hℓρ hlsρ hsurjρ hinf_i
    obtain ⟨r, hr, hdef_i⟩ := ih.eval hs₄ hΓ hden_i hρ hevArg_i
    exact ⟨e', r, Targ, tArg, tExp, s₂, s₃, s₄, hs₂, hs₃, hden_i, hr, htArg_rep, hargTy, hdef_i, hevExp_i, hconv_i⟩
  choose es' rs Targs tArgs tExps s₂s s₃s s₄s hs₂s hs₃s hden hrs htArgRep hargTy hargDef hevExp hconv using hraw
  have hΔ' : TeleWF E (fun _ : Level ℓ => True) (Δ₀{fun j => ⟦rls j⟧}) (Δ{fun j => ⟦rls j⟧}) :=
    hΔ.instLevel (Q := fun _ => True) (fun j => ⟦rls j⟧) fun _ => trivial
  suffices hind : ∀ (k : Nat) (_ : k ≤ m) (i : Fin m), i.val < k →
      E[Γ] ⊢ ((es' i).instL fun j => ⟦lsρ j⟧).subst σρ ≡ rs i :
        ((Δ.entry (Nat.le_add_right a i.val) (by omega)).instL fun j => ⟦rls j⟧).subst
          (Fin.append σ₀ fun prev : Fin i.val =>
            ((es' ⟨prev.val, by omega⟩).instL fun j => ⟦lsρ j⟧).subst σρ) by
    exact ⟨hst', hargsSz, houtSz, es', rs, hden, hrs, fun i => hind m (Nat.le_refl m) i i.isLt⟩
  intro k
  induction k with
  | zero => intro _ i hi; omega
  | succ k ihk =>
    intro hk i hi
    by_cases hik : i.val < k
    · exact ihk (by omega) i hik
    · have hieq : i.val = k := by omega
      have hprev : ∀ q : Fin m, q < i →
          E[Γ] ⊢ ((es' q).instL fun j => ⟦lsρ j⟧).subst σρ :
            (Ctx.entry (InstLevel.inst (fun j => (⟦rls j⟧ : Level ℓ)) Δ) (Nat.le_add_right a q.val) (Nat.add_lt_add_left q.isLt a)).subst
              (Fin.append σ₀ fun prev : Fin q.val =>
                ((es' (prev.castLE q.isLt.le)).instL fun j => ⟦lsρ j⟧).subst σρ) := by
        intro q hq
        rw [ctx_entry_instL]
        exact (ihk (by omega) q (Nat.lt_of_lt_of_eq (Fin.lt_def.mp hq) hieq)).left
      have ⟨u, hΔi_ty⟩ := TeleWF.entry_isType hΔ' i hσ₀wf hprev
      rw [ctx_entry_instL] at hΔi_ty
      have hsubCongr : E[Γ] ⊢
          ((Δ.entry (Nat.le_add_right a i.val) (by omega)).instL fun j => ⟦rls j⟧).subst
            (Fin.append σ₀ fun prev : Fin i.val =>
              ((es' ⟨prev.val, by omega⟩).instL fun j => ⟦lsρ j⟧).subst σρ) ≡
          ((Δ.entry (Nat.le_add_right a i.val) (by omega)).instL fun j => ⟦rls j⟧).subst
            (Fin.append σ₀ fun prev : Fin i.val => rs ⟨prev.val, by omega⟩) : .sort u := by
        apply Defeq.subst_congr_or_eq hE hΓ _ hΔi_ty
        intro v
        cases v using Fin.addCases with
        | left p => exact .inl (by simp)
        | right q =>
          have hqlt : q.val < i.val := q.isLt
          exact .inr ⟨_, by simpa [Fin.castLE] using ihk (by omega) ⟨q.val, by omega⟩ (by dsimp; omega)⟩
      have hteleEnv := envRep_append_prefix hinit houtSz hrs i.val (Nat.le_of_lt i.isLt)
      have hteleDen := htele.entries i.val (by omega)
      obtain ⟨rExp, hrExp, hdefExp⟩ := ih.eval (hs₂s i) hΓ hteleDen hteleEnv (hevExp i)
      have hExpEq := hdefExp (.sort u) hsubCongr.right
      have ⟨_, hTargSort⟩ := (hargTy i).regular
      have hconvEq := ih.conv (hs₃s i) hΓ (htArgRep i) hrExp hTargSort hExpEq.right (hconv i)
      have hargTy_Δ : E[Γ] ⊢ ((es' i).instL fun j => ⟦lsρ j⟧).subst σρ :
          ((Δ.entry (Nat.le_add_right a i.val) (by omega)).instL fun j => ⟦rls j⟧).subst
            (Fin.append σ₀ fun prev : Fin i.val =>
              ((es' ⟨prev.val, by omega⟩).instL fun j => ⟦lsρ j⟧).subst σρ) :=
        ((TypeEq.ofDefEq hconvEq).trans ((TypeEq.ofDefEq hExpEq.symm).trans (.ofDefEq hsubCongr.symm))).conv (hargTy i)
      exact hargDef i _ hargTy_Δ

private theorem checkTele_sound_zero {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓρ kρ ℓ₀ m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ρ : VEnv} {lsρ : Fin ℓρ → RawLevel ℓ} {σρ : Subst ζ ℓ kρ n}
    {Δ : Ctx ζ ℓ₀ 0 m} {P : Level ℓ₀ → Prop}
    {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {tele args : Array KExpr} {out : Array Val} {st st' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hρ : EnvRep E Γ ρ lsρ σρ) (hσρ : EnvTyped E Γ σρ)
    (hℓρ : ℓρ = ℓ) (hlsρ : ∀ j : Fin ℓρ, (⟦lsρ j⟧ : Level ℓ) = Level.param (j.cast hℓρ))
    (hsurjρ : ∃ τ : Ren n kρ, ∀ j : Var n, σρ (τ j) = .var j)
    (hΔ : TeleWF E P .nil Δ)
    (hinit : EnvRep E Γ (VEnv.mk fls []) rls Fin.elim0)
    (htele : KTele.Denotes E ℓ₀ 0 m tele Δ)
    (hcheck : checkTeleStore (inferM kE ka ℓ fuel n · ρ) (evalM kE ka ℓ fuel · ρ)
      (evalM kE ka ℓ fuel) (convM kE ka ℓ fuel n) fls [] tele args st = some (out, st')) :
    StoreInv E ℓ st' ∧ args.size = m ∧ out.size = m ∧
      ∃ (es' : Fin m → Expr ζ ℓρ kρ) (rs : Fin m → Expr ζ ℓ n),
        (∀ i : Fin m, KExpr.Denotes E ℓρ kρ (args[i.val]'(by
          have := (checkTeleStore_eq_some hst
            (fun _ _ _ _ hi hf => ih.infer_inv hi hf)
            (fun _ _ _ _ hi hf => ih.eval_inv hi hf)
            (fun _ _ _ _ _ hi hf => ih.eval_inv hi hf)
            (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hcheck).2.1
          have := htele.size; omega)) (es' i)) ∧
        (∀ i : Fin m, Val.Rep E Γ (out[i.val]'(by
          have := (checkTeleStore_eq_some hst
            (fun _ _ _ _ hi hf => ih.infer_inv hi hf)
            (fun _ _ _ _ hi hf => ih.eval_inv hi hf)
            (fun _ _ _ _ _ hi hf => ih.eval_inv hi hf)
            (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hcheck).2.2.1
          have := htele.size; omega)) (rs i)) ∧
        ∀ i : Fin m,
          E[Γ] ⊢ ((es' i).instL fun j => ⟦lsρ j⟧).subst σρ ≡ rs i :
            ((Δ.entry (Nat.zero_le i.val) i.isLt).instL fun j => ⟦rls j⟧).subst
              (fun prev : Fin i.val =>
                ((es' ⟨prev.val, by omega⟩).instL fun j => ⟦lsρ j⟧).subst σρ) := by
  have haux : ∀ (b : Nat) (hb : 0 + m = b) (Δ : Ctx ζ ℓ₀ 0 b)
      (hΔ : TeleWF E P .nil Δ) (htele' : KTele.Denotes E ℓ₀ 0 b tele Δ),
      StoreInv E ℓ st' ∧ args.size = m ∧ out.size = m ∧
        ∃ (es' : Fin m → Expr ζ ℓρ kρ) (rs : Fin m → Expr ζ ℓ n),
          (∀ i : Fin m, KExpr.Denotes E ℓρ kρ (args[i.val]'(by
            have := (checkTeleStore_eq_some hst
              (fun _ _ _ _ hi hf => ih.infer_inv hi hf)
              (fun _ _ _ _ hi hf => ih.eval_inv hi hf)
              (fun _ _ _ _ _ hi hf => ih.eval_inv hi hf)
              (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hcheck).2.1
            have := htele'.size; omega)) (es' i)) ∧
          (∀ i : Fin m, Val.Rep E Γ (out[i.val]'(by
            have := (checkTeleStore_eq_some hst
              (fun _ _ _ _ hi hf => ih.infer_inv hi hf)
              (fun _ _ _ _ hi hf => ih.eval_inv hi hf)
              (fun _ _ _ _ _ hi hf => ih.eval_inv hi hf)
              (fun _ _ _ _ _ hi hf => ih.conv_inv hi hf) hcheck).2.2.1
            have := htele'.size; omega)) (rs i)) ∧
          ∀ i : Fin m,
            E[Γ] ⊢ ((es' i).instL fun j => ⟦lsρ j⟧).subst σρ ≡ rs i :
              ((Δ.entry (Nat.zero_le i.val) (by omega)).instL fun j => ⟦rls j⟧).subst
                (fun prev : Fin i.val =>
                  ((es' ⟨prev.val, by omega⟩).instL fun j => ⟦lsρ j⟧).subst σρ) := by
    rintro _ rfl Δ hΔ htele'
    have hσ₀ : E[Γ] ⊢ (Fin.elim0 : Subst ζ ℓ 0 n) ⊣ Ctx.instL (fun j => ⟦rls j⟧) (.nil : Ctx ζ ℓ₀ 0 0) :=
      fun v => v.elim0
    obtain ⟨hst', h1, h2, es', rs, hd, hr, heq⟩ := checkTele_sound hE ih hst hΓ hρ hσρ hℓρ hlsρ hsurjρ hΔ hinit hσ₀ htele' hcheck
    refine ⟨hst', h1, h2, es', rs, hd, hr, fun i => ?_⟩
    have hi := heq i
    have hcast : ∀ {a b : Nat} (hab : a = b) (e₁ : Expr ζ ℓ a) (e₂ : Expr ζ ℓ b)
        (σ₁ : Subst ζ ℓ a n) (σ₂ : Subst ζ ℓ b n),
        e₁ ≍ e₂ → (∀ (v₁ : Fin a) (v₂ : Fin b), v₁.val = v₂.val → σ₁ v₁ = σ₂ v₂) →
        e₁.subst σ₁ = e₂.subst σ₂ := by
      rintro _ _ rfl e₁ e₂ σ₁ σ₂ he hσ
      cases eq_of_heq he
      congr 1; funext v; exact hσ v v rfl
    have hEntryHeq : ∀ (p₁ p₂ : Nat) (hp : p₁ = p₂) (h1 : 0 ≤ p₁) (h2 : p₁ < 0 + m)
        (h3 : 0 ≤ p₂) (h4 : p₂ < 0 + m),
        ((Δ.entry h1 h2).instL fun j => ⟦rls j⟧) ≍ ((Δ.entry h3 h4).instL fun j => ⟦rls j⟧) := by
      rintro _ _ rfl _ _ _ _; rfl
    have heqTy :
        ((Δ.entry (Nat.le_add_right 0 i.val) (by omega)).instL fun j => ⟦rls j⟧).subst
          (Fin.append Fin.elim0 fun prev : Fin i.val =>
            ((es' ⟨prev.val, by omega⟩).instL fun j => ⟦lsρ j⟧).subst σρ) =
        ((Δ.entry (Nat.zero_le i.val) (by omega)).instL fun j => ⟦rls j⟧).subst
          (fun prev : Fin i.val =>
            ((es' ⟨prev.val, by omega⟩).instL fun j => ⟦lsρ j⟧).subst σρ) :=
      hcast (Nat.zero_add i.val) _ _ _ _
        (hEntryHeq (0 + i.val) i.val (Nat.zero_add i.val) _ _ _ _)
        (fun v₁ v₂ hv => by
          cases v₁ using Fin.addCases with
          | left z => exact z.elim0
          | right q =>
            have hq : q.val = v₂.val := by simpa using hv
            simp [hq])
    rw [heqTy] at hi
    exact hi
  exact haux m (Nat.zero_add m) Δ hΔ htele

private theorem ctx_entry_eq_proj {ζ : Sigs} {ℓ a k : Nat} (Δ : Ctx ζ ℓ a (a + k)) (i : Fin k) :
    Δ.entry (Nat.le_add_right a i.val) (Nat.add_lt_add_left i.isLt a) = Δ.proj i := by
  induction i using Fin.lastInduction with
  | last => cases Δ with | snoc _ _ => simp [Ctx.entry_snoc_self, Ctx.proj_last]
  | cast f ih =>
    cases Δ with
    | snoc _ _ =>
      simp [Ctx.entry_snoc_of_lt _ _ _ _ (Nat.add_lt_add_left f.isLt a), Ctx.proj_castSucc, ih]

private theorem envRep_init_params {ζ : Sigs} {E : Env ζ} {ℓ n ℓ₀ m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {fls : Array FLevel} {vps : Array Val}
    {rls : Fin ℓ₀ → RawLevel ℓ} {rps : Fin m → Expr ζ ℓ n}
    (hinit0 : EnvRep E Γ (VEnv.mk fls []) rls Fin.elim0)
    (hvpsSz : vps.size = m)
    (hrps : ∀ p : Fin m, Val.Rep E Γ (vps[p.val]'(hvpsSz.symm ▸ p.isLt)) (rps p)) :
    EnvRep E Γ (VEnv.mk fls vps.toList.reverse) rls rps := by
  cases hinit0 with | mk hls hdls _ _ =>
  refine .mk hls hdls (by simp [hvpsSz]) fun idx hidx => ?_
  rw [List.getElem_reverse]
  simp only [Array.length_toList, hvpsSz, Array.getElem_toList]
  exact hrps ⟨m - 1 - idx, by omega⟩

private theorem buildGenericParamsM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {ℓ fuel : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {kI : KInductive}
    {fls : Array FLevel} {rls : Fin ι.nlevels → RawLevel ℓ}
    {pAcc : List Val} {st st' : Store}
    (hE : EnvWF E) (ih : FuelSound kE ka E ℓ fuel) (hst : StoreInv E ℓ st)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j))
    (hbuild : buildGenericParamsM (evalM kE ka ℓ fuel) fls kI.params st = some (pAcc, st')) :
    StoreInv E ℓ st' ∧ pAcc.length = ι.nparams ∧
      EnvRep E ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)})
        (VEnv.mk fls pAcc) rls Subst.id := by
  have hB := hE.inductiveWF η
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hparamsWF : TeleWF E (fun _ => True) .nil ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}) := by
    simpa using hB.params.instLevel (Q := fun _ => True) (fun j => (⟦rls j⟧ : Level ℓ)) fun _ => trivial
  have hΓ₀ : E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}] ⊢ ok := by
    simpa using hparamsWF.appendCtxWF (Γ := .nil) .nil
  have hgo : ∀ (rem : Nat) (i : Nat) (acc : List Val) (s0 : Store)
      (_ : rem = kI.params.size - i) (_ : i ≤ kI.params.size)
      (_ : StoreInv E ℓ s0) (_ : acc.length = i),
      (∀ (idx : Nat) (hidx : idx < i),
        Val.Rep E ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)})
          (acc[idx]'(by omega)) (.var ⟨i - 1 - idx, by omega⟩)) →
      buildGenericParamsM.go (evalM kE ka ℓ fuel) fls kI.params i acc s0 = some (pAcc, st') →
      StoreInv E ℓ st' ∧ pAcc.length = ι.nparams ∧
        EnvRep E ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)})
          (VEnv.mk fls pAcc) rls Subst.id := by
    intro rem
    induction rem with
    | zero =>
      intro i acc s0 hrem hle hs0 hlen hacc hb
      have hi : i = kI.params.size := by omega
      subst hi
      unfold buildGenericParamsM.go at hb
      simp only [lt_irrefl, ↓reduceDIte] at hb
      obtain ⟨rfl, rfl⟩ := storeM_pure_eq_some hb
      refine ⟨hs0, by omega, EnvRep.mk hls hdls (by omega) fun idx hidx => ?_⟩
      simpa [Subst.id, hnp] using hacc idx (by omega)
    | succ rem ihR =>
      intro i acc s0 hrem hle hs0 hlen hacc hb
      have hi_lt : i < kI.params.size := by omega
      unfold buildGenericParamsM.go at hb
      simp only [hi_lt, ↓reduceDIte] at hb
      obtain ⟨vty, s1, hev, hb⟩ := storeM_bind_eq_some hb
      have hs1 := ih.eval_inv hs0 hev
      have hρi : EnvRep E ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)})
          (VEnv.mk fls acc) rls (fun v : Var (0 + i) => .var ⟨v.val, by omega⟩) :=
        EnvRep.mk hls hdls (by omega) fun idx hidx => by
          have hfin : (⟨0 + i - 1 - idx, by omega⟩ : Var (0 + i)).val = i - 1 - idx := by simp
          have := hacc idx (by omega)
          simpa [hfin] using this
      have hentDen := hden.params.entries i (by omega)
      obtain ⟨rTy, hrTy, hdefTy⟩ := ih.eval hs0 hΓ₀ hentDen hρi hev
      have hi_np : i < ι.nparams := by omega
      have hvarTy : E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}] ⊢
          .var ⟨i, hi_np⟩ : ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}).get ⟨i, hi_np⟩ :=
        hΓ₀.var ⟨i, hi_np⟩
      have hgetEq : ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}).get ⟨i, hi_np⟩ =
          (((E.get η).block.params.entry (Nat.zero_le (0 + i)) (by omega)).instL fun j => ⟦rls j⟧).subst
            (fun v : Var (0 + i) => .var ⟨v.val, by omega⟩) := by
        have h1 := Ctx.get_subst ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}) Subst.id ⟨i, hi_np⟩ i hi_np rfl
        rw [Expr.subst_id, ← Ctx.entry_instL] at h1
        rw [h1]
        have haux : ∀ (a : Nat) (ha : a = i) (h1 : 0 ≤ a) (h2 : a < ι.nparams),
            (((E.get η).block.params.entry (Nat.zero_le i) hi_np).instL fun j => ⟦rls j⟧).subst
              (fun v : Var i => .var ⟨v.val, Nat.lt_trans v.isLt hi_np⟩) =
            (((E.get η).block.params.entry h1 h2).instL fun j => ⟦rls j⟧).subst
              (fun v : Var a => .var ⟨v.val, Nat.lt_trans v.isLt h2⟩) := by
          rintro _ rfl _ _; rfl
        exact haux (0 + i) (Nat.zero_add i) _ _
      have hgetSort : ∃ u, E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}] ⊢
          ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}).get ⟨i, hi_np⟩ : .sort u :=
        hvarTy.regular
      obtain ⟨u, hu⟩ := hgetSort
      have htyEq := hdefTy (.sort u) (hgetEq ▸ hu)
      have hnewRep : Val.Rep E ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)})
          (.neutral (.var i vty) []) (.var ⟨i, hi_np⟩) :=
        .neutral (sp' := []) (.var hi_np hrTy (hgetEq ▸ TypeEq.ofDefEq htyEq)) rfl
          (fun _ h => absurd h (by simp))
      refine ihR (i + 1) ((.neutral (.var i vty) []) :: acc) s1 (by omega) (by omega) hs1
        (by simp [hlen]) (fun idx hidx => ?_) hb
      cases idx with
      | zero => simpa using hnewRep
      | succ j =>
        have hj : j < i := by omega
        have hfin : (⟨i + 1 - 1 - (j + 1), by omega⟩ : Var ι.nparams) = ⟨i - 1 - j, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [List.getElem_cons_succ, hfin]
        exact hacc j hj
  exact hgo kI.params.size 0 [] st (by omega) (Nat.zero_le _) hst rfl (fun _ hi => by omega) hbuild

private theorem instSubst_noProj_lift_hρ {ζ : Sigs} {E : Env ζ} {ℓ k n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {A : Expr ζ ℓ n} {ρ₁ ρ₂ : Subst ζ ℓ k n}
    (hρ : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
      ∀ (v : Var k) (U : Expr ζ ℓ p),
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) : U →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) ≡ Expr.wkLE hnp (ρ₂ v) : U) :
    ∀ (p : Nat) (hnp : n + 1 ≤ p) (Δ : Ctx ζ ℓ (n + 1) p), E[Γ.snoc A ++ Δ] ⊢ ok →
      ∀ (v : Var (k + 1)) (U : Expr ζ ℓ p),
        E[Γ.snoc A ++ Δ] ⊢ Expr.wkLE hnp (ρ₁.lift v) : U →
        E[Γ.snoc A ++ Δ] ⊢ Expr.wkLE hnp (ρ₁.lift v) ≡ Expr.wkLE hnp (ρ₂.lift v) : U := by
  intro p hnp Δ hΓΔ v U hu₁
  cases v using Fin.lastCases with
  | last =>
    simp only [Subst.lift_last] at hu₁ ⊢
    exact hu₁
  | cast u =>
    simp only [Subst.lift_castSucc, Expr.wkLE_wk] at hu₁ ⊢
    have hΔ' : ∀ {q : Nat} (Δ' : Ctx ζ ℓ (n + 1) q), Γ.snoc A ++ Δ' = Γ ++ (Ctx.snoc .nil A ++ Δ') := by
      intro q Δ'
      induction Δ' with
      | nil => rfl
      | snoc _ _ ih => exact congrArg (Ctx.snoc · _) ih
    rw [hΔ' Δ] at hΓΔ hu₁ ⊢
    exact hρ p (Nat.le_of_succ_le hnp) (Ctx.snoc .nil A ++ Δ) hΓΔ u U hu₁

set_option maxHeartbeats 800000 in
-- 17-case well-founded recursion over `KExpr.instSubst`
private theorem instSubst_defeq_of_left_typed {ζ : Sigs} {E : Env ζ} {ℓ ℓ₀ m k : Nat}
    {fls : Array FLevel} {rls : Fin ℓ₀ → RawLevel ℓ}
    {subs : Array KExpr} {σ₀ : Subst ζ ℓ m k}
    (hE : EnvWF E)
    (hfls : fls.size = ℓ₀)
    (hdfls : ∀ j : Fin ℓ₀, FLevel.Denotes (fls[j.val]'(hfls.symm ▸ j.isLt)) (rls j))
    (hsubs : subs.size = m)
    (hdsubs : ∀ i : Fin m, KExpr.Denotes E ℓ k (subs[i.val]'(hsubs.symm ▸ i.isLt)) (σ₀ i))
    {Γ₀ : Ctx ζ ℓ 0 k}
    {c : Nat} {e : KExpr} {e₀ : Expr ζ ℓ₀ (m + c)}
    (hnoProj : e.noProj = true)
    (he₀ : KExpr.Denotes E ℓ₀ (m + c) e e₀)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ : Expr ζ ℓ (k + c)}
    {ρ₁ ρ₂ : Subst ζ ℓ (k + c) n} {T : Expr ζ ℓ n}
    (hσ₀Ty : ∀ i : Fin m, e₀.mentions (Ren.wkN c i) = true → ∃ U, E[Γ₀] ⊢ σ₀ i : U)
    (hΓ : E[Γ] ⊢ ok)
    (he₁ : KExpr.Denotes E ℓ (k + c) (e.instSubst fls subs c) e₁)
    (hρ : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
      ∀ (v : Var (k + c)) (U : Expr ζ ℓ p),
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) : U →
        E[Γ ++ Δ] ⊢ Expr.wkLE hnp (ρ₁ v) ≡ Expr.wkLE hnp (ρ₂ v) : U)
    (hbase : ∃ (hkn : k ≤ n) (Δ₀ : Ctx ζ ℓ k n), Γ = Γ₀ ++ Δ₀ ∧
      ∀ v : Var k, ρ₂ (Ren.wkN c v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn⟩)
    (ht₁ : E[Γ] ⊢ e₁.subst ρ₁ : T) :
    E[Γ] ⊢ e₁.subst ρ₁ ≡ ((e₀.instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂ : T := by
  match e, he₀ with
  | .bvar idx, .bvar hidx =>
    unfold KExpr.instSubst at he₁
    by_cases hlt : idx < c
    · simp only [hlt, ↓reduceIte] at he₁
      cases he₁ with | bvar _ =>
      have hvar : (Expr.var (⟨m + c - 1 - idx, by omega⟩ : Var (m + c)) : Expr ζ ℓ₀ (m + c)) =
          .var (Fin.natAdd m ⟨c - 1 - idx, by omega⟩) := by
        congr 1; exact Fin.ext (by simp; omega)
      have hvarK : (⟨k + c - 1 - idx, by omega⟩ : Var (k + c)) =
          Fin.natAdd k ⟨c - 1 - idx, by omega⟩ := Fin.ext (by simp; omega)
      rw [hvar]
      simp only [Expr.instL, Expr.subst, Subst.liftN_var, ← hvarK]
      simpa [Expr.wkLE_refl] using hρ n (Nat.le_refl n) .nil hΓ ⟨k + c - 1 - idx, by omega⟩ T
        (by simpa [Expr.wkLE_refl] using ht₁)
    · simp only [hlt, ↓reduceIte] at he₁
      have hidx' : idx - c < m := by omega
      have hidx'Sz : idx - c < subs.size := by omega
      simp only [hidx'Sz, ↓reduceDIte] at he₁
      let i : Fin m := ⟨m - 1 - (idx - c), by omega⟩
      have hget : subs[subs.size - 1 - (idx - c)] = subs[i.val]'(hsubs.symm ▸ i.isLt) := by
        congr 1; simp [i, hsubs]
      rw [hget] at he₁
      have hvar : (⟨m + c - 1 - idx, by omega⟩ : Var (m + c)) = Ren.wkN c i :=
        Fin.ext (by simp [Ren.wkN, i]; omega)
      rw [hvar] at hσ₀Ty ⊢
      have hment : (Expr.var (Ren.wkN c i) : Expr ζ ℓ₀ (m + c)).mentions (Ren.wkN c i) = true := by
        simp [Expr.mentions]
      obtain ⟨U, hU⟩ := hσ₀Ty i hment
      have hsub2 : ((Expr.var (Ren.wkN c i) : Expr ζ ℓ₀ (m + c)).instL fun j => ⟦rls j⟧).subst (σ₀.liftN c) =
          (σ₀ i).wkN c := by
        simp only [Expr.instL, Expr.subst]
        exact Subst.liftN_castAdd σ₀ i c
      rw [hsub2]
      obtain ⟨hkn, Δ₀, rfl, hρ₂base⟩ := hbase
      have hwkEq : ((σ₀ i).wkN c).subst ρ₂ = Expr.wkLE hkn (σ₀ i) := by
        rw [Expr.wkN_eq_rename, Expr.rename_subst, Expr.wkLE, ← Expr.subst_id ((σ₀ i).rename _), Expr.rename_subst]
        congr 1; funext v; exact hρ₂base v
      have ht₂ : E[Γ₀ ++ Δ₀] ⊢ ((σ₀ i).wkN c).subst ρ₂ : Expr.wkLE hkn U := by
        rw [hwkEq]; exact Defeq.wkLE hkn Δ₀ hU
      have he₂ : KExpr.Denotes E ℓ (k + c) ((subs[i.val]'(hsubs.symm ▸ i.isLt)).lift 0 c) ((σ₀ i).wkN c) := by
        have h := KExpr.lift_denotes (c := 0) (d := c) (hdsubs i)
        simpa [Ren.liftN, Expr.wkN_eq_rename] using h
      have hcoh := KExpr.Denotes.subst_coherent hE he₁ he₂ hΓ (ls := Level.param)
        (fun p hnp Δ hΓΔ v U₁ _ hu₁ _ => hρ p hnp Δ hΓΔ v U₁ hu₁)
        (by rw [Expr.instL_param]; exact ht₁)
        (by rw [Expr.instL_param]; exact ht₂)
      simpa [Expr.instL_param] using hcoh
  | .sort fl, @KExpr.Denotes.sort _ _ _ _ _ rl hrl =>
    unfold KExpr.instSubst at he₁
    cases he₁ with | sort hrl₁ =>
    have heq := hrl₁.unique (hrl.inst hfls hdfls)
    subst heq
    simp only [Expr.instL, Expr.subst] at ht₁ ⊢
    rw [level_inst_mk rls rl]
    exact ht₁
  | .const pos fls', .const hlu hsz hdrls =>
    unfold KExpr.instSubst at he₁
    cases he₁ with | const hlu₁ hsz₁ hdrls₁ =>
    cases Option.some.inj (hlu.symm.trans hlu₁)
    have hleq : ∀ j, _ = _ := fun j =>
      (hdrls₁ j).unique (by
        have h : FLevel.Denotes (fls'[j.val].inst fls) _ := (hdrls j).inst hfls hdfls
        simpa only [Array.getElem_map] using h)
    have hfn := funext fun j =>
      (congrArg (Quotient.mk (RawLevel.setoid ℓ)) (hleq j)).trans (level_inst_mk _ _).symm
    simp only [Expr.instL, Expr.subst] at ht₁ ⊢
    rwa [← hfn]
  | .ind pos s fls' fps fis, .ind hs hlu hls hdls hps hdps his hdis =>
    unfold KExpr.instSubst at he₁
    cases he₁ with | ind hs₁ hlu₁ hls₁ hdls₁ hps₁ hdps₁ his₁ hdis₁ =>
    cases Option.some.inj (hlu.symm.trans hlu₁)
    simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
    have hleq : ∀ j, _ = _ := fun j =>
      (hdls₁ j).unique (by
        have h : FLevel.Denotes (fls'[j.val].inst fls) _ := (hdls j).inst hfls hdfls
        simpa only [Array.getElem_map] using h)
    have hfn := funext fun j =>
      (congrArg (Quotient.mk (RawLevel.setoid ℓ)) (hleq j)).trans (level_inst_mk _ _).symm
    simp only [Expr.instL, Expr.subst] at ht₁ ⊢
    rw [← hfn]
    have ⟨ps₁', is₁', hps₁', his₁', hT₁⟩ := Defeq.ind_inv ht₁
    have hps' : ∀ p, E[Γ] ⊢ ps₁' p ≡ _ : _ := fun p => by
      have hp_np : (fps[p.val]'(hps.symm ▸ p.isLt)).noProj = true := by
        have h := Array.all_eq_true.mp hnoProj.1 p.val (by simp [hps])
        simpa using h
      have hment : ∀ i : Fin m, _ → ∃ U, E[Γ₀] ⊢ σ₀ i : U := fun i hm =>
        hσ₀Ty i (by simp [Expr.mentions, List.any_eq_true]; exact Or.inl ⟨p, hm⟩)
      have _ : sizeOf (fps[p.val]'(hps.symm ▸ p.isLt)) < sizeOf fps :=
        Array.sizeOf_lt_of_mem (Array.getElem_mem _)
      have hd1 := hdps₁ p
      simp only [Array.getElem_map, Array.getElem_attach] at hd1
      exact (hps₁' p).trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs
        hp_np (hdps p) hment hΓ hd1 hρ hbase (hps₁' p).right)
    have his' : ∀ i, E[Γ] ⊢ is₁' i ≡ _ : _ := fun i => by
      have hi_np : (fis[i.val]'(his.symm ▸ i.isLt)).noProj = true := by
        have h := Array.all_eq_true.mp hnoProj.2 i.val (by simp [his])
        simpa using h
      have hment : ∀ j : Fin m, _ → ∃ U, E[Γ₀] ⊢ σ₀ j : U := fun j hm =>
        hσ₀Ty j (by simp [Expr.mentions, List.any_eq_true]; exact Or.inr ⟨i, hm⟩)
      have _ : sizeOf (fis[i.val]'(his.symm ▸ i.isLt)) < sizeOf fis :=
        Array.sizeOf_lt_of_mem (Array.getElem_mem _)
      have hd1 := hdis₁ i
      simp only [Array.getElem_map, Array.getElem_attach] at hd1
      exact (his₁' i).trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs
        hi_np (hdis i) hment hΓ hd1 hρ hbase (his₁' i).right)
    exact hT₁.symm.conv ((Defeq.indDF hps₁' his₁').symm.trans (Defeq.indDF hps' his'))
  | .ctor pos s ci fls' fps ffds frec, .ctor (ι := ι) hs hc hlu hls hdls hps hdps hfds hdfds hrec hdrec =>
    unfold KExpr.instSubst at he₁
    cases he₁ with | ctor hs₁ hc₁ hlu₁ hls₁ hdls₁ hps₁ hdps₁ hfds₁ hdfds₁ hrec₁ hdrec₁ =>
    cases Option.some.inj (hlu.symm.trans hlu₁)
    simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
    have hleq : ∀ j, _ = _ := fun j =>
      (hdls₁ j).unique (by
        have h : FLevel.Denotes (fls'[j.val].inst fls) _ := (hdls j).inst hfls hdfls
        simpa only [Array.getElem_map] using h)
    have hfn := funext fun j =>
      (congrArg (Quotient.mk (RawLevel.setoid ℓ)) (hleq j)).trans (level_inst_mk _ _).symm
    simp only [Expr.instL, Expr.subst] at ht₁ ⊢
    rw [← hfn]
    have hB := hE.inductiveWF ‹Head ζ (.inductive ι)›
    have ⟨ps₁', fds₁', rec₁', hps₁', hfds₁', hrec₁', _, hT₁⟩ := Defeq.ctor_inv ht₁
    have hps' : ∀ p, E[Γ] ⊢ ps₁' p ≡ _ : _ := fun p => by
      have hp_np : (fps[p.val]'(hps.symm ▸ p.isLt)).noProj = true := by
        have h := Array.all_eq_true.mp hnoProj.1.1 p.val (by simp [hps])
        simpa using h
      have hment : ∀ i : Fin m, _ → ∃ U, E[Γ₀] ⊢ σ₀ i : U := fun i hm =>
        hσ₀Ty i (by simp [Expr.mentions, List.any_eq_true]; exact Or.inl (Or.inl ⟨p, hm⟩))
      have _ : sizeOf (fps[p.val]'(hps.symm ▸ p.isLt)) < sizeOf fps :=
        Array.sizeOf_lt_of_mem (Array.getElem_mem _)
      have hd1 := hdps₁ p; simp only [Array.getElem_map, Array.getElem_attach] at hd1
      exact (hps₁' p).trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs
        hp_np (hdps p) hment hΓ hd1 hρ hbase (hps₁' p).right)
    have hfds' : ∀ f, E[Γ] ⊢ fds₁' f ≡ _ : _ := fun f => by
      have hf_np : (ffds[f.val]'(hfds.symm ▸ f.isLt)).noProj = true := by
        have h := Array.all_eq_true.mp hnoProj.1.2 f.val (by simp [hfds])
        simpa using h
      have hment : ∀ i : Fin m, _ → ∃ U, E[Γ₀] ⊢ σ₀ i : U := fun i hm =>
        hσ₀Ty i (by simp [Expr.mentions, List.any_eq_true]; exact Or.inl (Or.inr ⟨f, hm⟩))
      have _ : sizeOf (ffds[f.val]'(hfds.symm ▸ f.isLt)) < sizeOf ffds :=
        Array.sizeOf_lt_of_mem (Array.getElem_mem _)
      have hd1 := hdfds₁ f; simp only [Array.getElem_map, Array.getElem_attach] at hd1
      exact (hfds₁' f).trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs
        hf_np (hdfds f) hment hΓ hd1 hρ hbase (hfds₁' f).right)
    have hrec' : ∀ r, E[Γ] ⊢ rec₁' r ≡ _ : _ := fun r => by
      have hr_np : (frec[r.val]'(hrec.symm ▸ r.isLt)).noProj = true := by
        have h := Array.all_eq_true.mp hnoProj.2 r.val (by simp [hrec])
        simpa using h
      have hment : ∀ i : Fin m, _ → ∃ U, E[Γ₀] ⊢ σ₀ i : U := fun i hm =>
        hσ₀Ty i (by simp [Expr.mentions, List.any_eq_true]; exact Or.inr ⟨r, hm⟩)
      have _ : sizeOf (frec[r.val]'(hrec.symm ▸ r.isLt)) < sizeOf frec :=
        Array.sizeOf_lt_of_mem (Array.getElem_mem _)
      have hd1 := hdrec₁ r; simp only [Array.getElem_map, Array.getElem_attach] at hd1
      exact (hrec₁' r).trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs
        hr_np (hdrec r) hment hΓ hd1 hρ hbase (hrec₁' r).right)
    have hleft := Defeq.ctorDF hps₁' hfds₁' hrec₁'
      (fun f => hB.ordinaryFieldExpr_congr _ _ f hps₁' (fun g _ => hfds₁' g))
      (fun f => (hB.recursiveFieldExpr_congr _ _ f hps₁' hfds₁').choose_spec)
      (Defeq.indDF hps₁' fun i => hB.targetIndex_congr _ _ i hps₁' hfds₁')
    have hright := Defeq.ctorDF hps' hfds' hrec'
      (fun f => hB.ordinaryFieldExpr_congr _ _ f hps' (fun g _ => hfds' g))
      (fun f => (hB.recursiveFieldExpr_congr _ _ f hps' hfds').choose_spec)
      (Defeq.indDF hps' fun i => hB.targetIndex_congr _ _ i hps' hfds')
    exact hT₁.symm.conv (hleft.symm.trans hright)
  | .recr pos sNat fls' fl' fps fms fmins fis fmaj,
      .recr (ι := ι) (s := s) hlu hs hls hdls hdl hps hdps hms hdms hmins hdmins his hdis hdmaj =>
    unfold KExpr.instSubst at he₁
    cases he₁ with | recr hlu₁ hs₁ hls₁ hdls₁ hdl₁ hps₁ hdps₁ hms₁ hdms₁ hmins₁ hdmins₁ his₁ hdis₁ hdmaj₁ =>
    cases Option.some.inj (hlu.symm.trans hlu₁)
    have hseq := IndSig.sortIdxToSum_inj (hs.symm.trans hs₁)
    subst hseq
    simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
    have hleq : ∀ j, _ = _ := fun j =>
      (hdls₁ j).unique (by
        have h : FLevel.Denotes (fls'[j.val].inst fls) _ := (hdls j).inst hfls hdfls
        simpa only [Array.getElem_map] using h)
    have hfn := funext fun j =>
      (congrArg (Quotient.mk (RawLevel.setoid ℓ)) (hleq j)).trans (level_inst_mk _ _).symm
    have hlEq :=
      (congrArg (Quotient.mk (RawLevel.setoid ℓ)) (hdl₁.unique (hdl.inst hfls hdfls))).trans (level_inst_mk _ _).symm
    simp only [Expr.instL, Expr.subst] at ht₁ ⊢
    rw [← hfn, ← hlEq]
    have hB := hE.inductiveWF ‹Head ζ (.inductive ι)›
    have ⟨ps₁', ms₁', mins₁', is₁', maj₁', hallowed, hps₁', hms₁', hmins₁', his₁', hmaj₁', hres₁', hT₁⟩ :=
      Defeq.recr_inv ht₁
    have hps' : ∀ p, E[Γ] ⊢ ps₁' p ≡ _ : _ := fun p => by
      have hp_np : (fps[p.val]'(hps.symm ▸ p.isLt)).noProj = true := by
        have h := Array.all_eq_true.mp hnoProj.1.1.1.1 p.val (by simp [hps])
        simpa using h
      have hment : ∀ i : Fin m, _ → ∃ U, E[Γ₀] ⊢ σ₀ i : U := fun i hm =>
        hσ₀Ty i (by simp [Expr.mentions, List.any_eq_true]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨p, hm⟩))))))
      have _ : sizeOf (fps[p.val]'(hps.symm ▸ p.isLt)) < sizeOf fps :=
        Array.sizeOf_lt_of_mem (Array.getElem_mem _)
      have hd1 := hdps₁ p; simp only [Array.getElem_map, Array.getElem_attach] at hd1
      exact (hps₁' p).trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs
        hp_np (hdps p) hment hΓ hd1 hρ hbase (hps₁' p).right)
    have hms' : ∀ t, E[Γ] ⊢ ms₁' t ≡ _ : _ := fun t => by
      have ht_np : (fms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)).noProj = true := by
        have h := Array.all_eq_true.mp hnoProj.1.1.1.2 (ι.motiveIdx t) (by simp [hms, ι.motiveIdx_lt t])
        simpa using h
      have _ : sizeOf (fms[ι.motiveIdx t]'(hms.symm ▸ ι.motiveIdx_lt t)) < sizeOf fms :=
        Array.sizeOf_lt_of_mem (Array.getElem_mem _)
      have hd1 := hdms₁ t; simp only [Array.getElem_map, Array.getElem_attach] at hd1
      exact (hms₁' t).trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs
        ht_np (hdms t) (fun i hm => hσ₀Ty i (by
          simp [Expr.mentions, List.any_eq_true]
          cases t with
          | inl s₀ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨s₀, hm⟩)))))
          | inr a₀ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a₀, hm⟩))))))
        hΓ hd1 hρ hbase (hms₁' t).right)
    have hmins' : ∀ t ci, E[Γ] ⊢ mins₁' t ci ≡ _ : _ := fun t ci => by
      have ht_np : (fmins[ι.minorIdx t ci]'(hmins.symm ▸ ι.minorIdx_lt t ci)).noProj = true := by
        have h := Array.all_eq_true.mp hnoProj.1.1.2 (ι.minorIdx t ci) (by simp [hmins, ι.minorIdx_lt t ci])
        simpa using h
      have _ : sizeOf (fmins[ι.minorIdx t ci]'(hmins.symm ▸ ι.minorIdx_lt t ci)) < sizeOf fmins :=
        Array.sizeOf_lt_of_mem (Array.getElem_mem _)
      have hd1 := hdmins₁ t ci; simp only [Array.getElem_map, Array.getElem_attach] at hd1
      exact (hmins₁' t ci).trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs
        ht_np (hdmins t ci) (fun i hm => hσ₀Ty i (by
          simp [Expr.mentions, List.any_eq_true]
          cases t with
          | inl s₀ => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s₀, ci, hm⟩)))
          | inr a₀ => exact Or.inl (Or.inl (Or.inr ⟨a₀, ci, hm⟩))))
        hΓ hd1 hρ hbase (hmins₁' t ci).right)
    have his' : ∀ i, E[Γ] ⊢ is₁' i ≡ _ : _ := fun i => by
      have hi_np : (fis[i.val]'(his.symm ▸ i.isLt)).noProj = true := by
        have h := Array.all_eq_true.mp hnoProj.1.2 i.val (by simp [his])
        simpa using h
      have hment : ∀ j : Fin m, _ → ∃ U, E[Γ₀] ⊢ σ₀ j : U := fun j hm =>
        hσ₀Ty j (by simp [Expr.mentions, List.any_eq_true]; exact Or.inl (Or.inr ⟨i, hm⟩))
      have _ : sizeOf (fis[i.val]'(his.symm ▸ i.isLt)) < sizeOf fis :=
        Array.sizeOf_lt_of_mem (Array.getElem_mem _)
      have hd1 := hdis₁ i; simp only [Array.getElem_map, Array.getElem_attach] at hd1
      exact (his₁' i).trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs
        hi_np (hdis i) hment hΓ hd1 hρ hbase (his₁' i).right)
    have hmaj' :=
      hmaj₁'.trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs
        hnoProj.2 hdmaj (fun j hm => hσ₀Ty j (by simp [Expr.mentions, hm]))
        hΓ hdmaj₁ hρ hbase hmaj₁'.right)
    have hres' := hB.motiveResult_congr s hΓ hps' (hms' s) his' hmaj'
    exact hT₁.symm.conv
      ((Defeq.recrDF hallowed hps₁' hms₁' hmins₁' his₁' hmaj₁' hres₁').symm.trans
        (Defeq.recrDF hallowed hps' hms' hmins' his' hmaj' hres'))
  | .quot pos fl' fα fr, @KExpr.Denotes.quot _ _ _ _ _ _ _ rl _ _ _ _ hlu hl hα hr =>
    unfold KExpr.instSubst at he₁
    cases he₁ with | @quot _ _ _ _ rl₁ _ _ _ _ hlu₁ hl₁ hα₁ hr₁ =>
    cases Option.some.inj (hlu.symm.trans hlu₁)
    simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
    have hlEq : (⟦rl₁⟧ : Level ℓ) = Level.inst (fun i => (⟦rls i⟧ : Level ℓ)) ⟦rl⟧ := by
      rw [hl₁.unique (hl.inst hfls hdfls)]; exact (level_inst_mk rls rl).symm
    simp only [Expr.instL, Expr.subst] at ht₁ ⊢
    rw [← hlEq]
    have ⟨hαt₁, hrt₁⟩ := Defeq.quot_formation_inv ht₁
    have hα' := instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.1 hα
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hα₁ hρ hbase hαt₁
    have hr' := instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.2 hr
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hr₁ hρ hbase hrt₁
    exact ht₁.quot_inv.symm.conv (.quotDF hα' hr')
  | .quotMk pos fl' fα fr fa, @KExpr.Denotes.quotMk _ _ _ _ _ _ _ rl _ _ _ _ _ _ hlu hl hα hr ha =>
    unfold KExpr.instSubst at he₁
    cases he₁ with | @quotMk _ _ _ _ rl₁ _ _ _ _ _ _ hlu₁ hl₁ hα₁ hr₁ ha₁ =>
    cases Option.some.inj (hlu.symm.trans hlu₁)
    simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
    have hlEq : (⟦rl₁⟧ : Level ℓ) = Level.inst (fun i => (⟦rls i⟧ : Level ℓ)) ⟦rl⟧ := by
      rw [hl₁.unique (hl.inst hfls hdfls)]; exact (level_inst_mk rls rl).symm
    simp only [Expr.instL, Expr.subst] at ht₁ ⊢
    rw [← hlEq]
    have ⟨α₁', r₁', a₁', hα₁', hr₁'', ha₁', hT₁⟩ := Defeq.quotMk_prem ht₁
    have hα' := hα₁'.trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.1.1 hα
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hα₁ hρ hbase hα₁'.right)
    have hr' := hr₁''.trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.1.2 hr
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hr₁ hρ hbase hr₁''.right)
    have ha' := ha₁'.trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.2 ha
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ ha₁ hρ hbase ha₁'.right)
    exact hT₁.symm.conv ((Defeq.quotMkDF hα₁' hr₁'' ha₁').symm.trans (Defeq.quotMkDF hα' hr' ha'))
  | .quotLift pos fl₁' fl₂' fα fr fβ ff fh fa,
      @KExpr.Denotes.quotLift _ _ _ _ _ _ _ _ rl₁ rl₂ _ _ _ _ _ _ _ _ _ _ _ _ hlu hl₁ hl₂ hα hr hβ hf hh ha =>
    unfold KExpr.instSubst at he₁
    cases he₁ with | @quotLift _ _ _ _ _ rl₁' rl₂' _ _ _ _ _ _ _ _ _ _ _ _ hlu₁ hl₁' hl₂' hα₁ hr₁ hβ₁ hf₁ hh₁ ha₁ =>
    cases Option.some.inj (hlu.symm.trans hlu₁)
    simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
    have hlEq₁ : (⟦rl₁'⟧ : Level ℓ) = Level.inst (fun i => (⟦rls i⟧ : Level ℓ)) ⟦rl₁⟧ := by
      rw [hl₁'.unique (hl₁.inst hfls hdfls)]; exact (level_inst_mk rls rl₁).symm
    have hlEq₂ : (⟦rl₂'⟧ : Level ℓ) = Level.inst (fun i => (⟦rls i⟧ : Level ℓ)) ⟦rl₂⟧ := by
      rw [hl₂'.unique (hl₂.inst hfls hdfls)]; exact (level_inst_mk rls rl₂).symm
    simp only [Expr.instL, Expr.subst] at ht₁ ⊢
    rw [← hlEq₁, ← hlEq₂]
    have ⟨α₁', r₁', β₁', f₁', h₁', a₁', hα₁', hr₁'', hβ₁', hf₁', hh₁', ha₁', hT₁⟩ := Defeq.quotLift_prem ht₁
    have hα' := hα₁'.trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.1.1.1.1.1 hα
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hα₁ hρ hbase hα₁'.right)
    have hr' := hr₁''.trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.1.1.1.1.2 hr
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hr₁ hρ hbase hr₁''.right)
    have hβ' := hβ₁'.trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.1.1.1.2 hβ
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hβ₁ hρ hbase hβ₁'.right)
    have hf' := hf₁'.trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.1.1.2 hf
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hf₁ hρ hbase hf₁'.right)
    have hh' := hh₁'.trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.1.2 hh
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hh₁ hρ hbase hh₁'.right)
    have ha' := ha₁'.trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.2 ha
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ ha₁ hρ hbase ha₁'.right)
    exact hT₁.symm.conv
      ((Defeq.quotLiftDF hα₁' hr₁'' hβ₁' hf₁' hh₁' ha₁').symm.trans
        (Defeq.quotLiftDF hα' hr' hβ' hf' hh' ha'))
  | .quotInd pos fl' fα fr fβ ff fa,
      @KExpr.Denotes.quotInd _ _ _ _ _ _ _ rl _ _ _ _ _ _ _ _ _ _ hlu hl hα hr hβ hf ha =>
    unfold KExpr.instSubst at he₁
    cases he₁ with | @quotInd _ _ _ _ rl₁ _ _ _ _ _ _ _ _ _ _ hlu₁ hl₁ hα₁ hr₁ hβ₁ hf₁ ha₁ =>
    cases Option.some.inj (hlu.symm.trans hlu₁)
    simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
    have hlEq : (⟦rl₁⟧ : Level ℓ) = Level.inst (fun i => (⟦rls i⟧ : Level ℓ)) ⟦rl⟧ := by
      rw [hl₁.unique (hl.inst hfls hdfls)]; exact (level_inst_mk rls rl).symm
    simp only [Expr.instL, Expr.subst] at ht₁ ⊢
    rw [← hlEq]
    have ⟨α₁', r₁', β₁', f₁', a₁', hα₁', hr₁'', hβ₁', hf₁', ha₁', hres₁', hT₁⟩ := Defeq.quotInd_prem ht₁
    have hα' := hα₁'.trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.1.1.1.1 hα
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hα₁ hρ hbase hα₁'.right)
    have hr' := hr₁''.trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.1.1.1.2 hr
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hr₁ hρ hbase hr₁''.right)
    have hβ' := hβ₁'.trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.1.1.2 hβ
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hβ₁ hρ hbase hβ₁'.right)
    have hf' := hf₁'.trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.1.2 hf
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hf₁ hρ hbase hf₁'.right)
    have ha' := ha₁'.trans (instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.2 ha
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ ha₁ hρ hbase ha₁'.right)
    have ⟨_, hm⟩ := hβ₁'.regular
    have ⟨⟨_, hq⟩, ⟨_, hp⟩⟩ := hm.forallE_inv
    have hres' : E[Γ] ⊢ .app β₁' a₁' ≡ .app _ _ : .prop :=
      .appDF hq hp hβ' ha' (hp.inst_congr ha')
    exact hT₁.symm.conv
      ((Defeq.quotIndDF hα₁' hr₁'' hβ₁' hf₁' ha₁' hres₁').symm.trans
        (Defeq.quotIndDF hα' hr' hβ' hf' ha' hres'))
  | .natLit np num, @KExpr.Denotes.natLit _ _ _ _ _ _ ηNat hlu =>
    unfold KExpr.instSubst at he₁
    cases he₁ with | natLit hlu₁ =>
    cases Option.some.inj (hlu.symm.trans hlu₁)
    rw [show Expr.instL (fun j => (⟦rls j⟧ : Level ℓ)) (Expr.natLit ηNat num) = Expr.natLit ηNat num from
      Expr.natLit_instL _ ηNat num, Expr.natLit_subst, Expr.natLit_subst, Expr.natLit_subst]
    rwa [Expr.natLit_subst] at ht₁
  | .strLit sp str, @KExpr.Denotes.strLit _ _ _ _ _ _ ηNat ηList ηChar ηOfNat ηOfList hN hL hC hON hOL =>
    unfold KExpr.instSubst at he₁
    cases he₁ with | strLit hN₁ hL₁ hC₁ hON₁ hOL₁ =>
    cases Option.some.inj (hN.symm.trans hN₁)
    cases Option.some.inj (hL.symm.trans hL₁)
    cases Option.some.inj (hC.symm.trans hC₁)
    cases Option.some.inj (hON.symm.trans hON₁)
    cases Option.some.inj (hOL.symm.trans hOL₁)
    have hsub : ∀ {a b : Nat} (σ : Subst ζ ℓ a b),
        (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str : Expr ζ ℓ a).subst σ =
        Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str := fun σ => by
      unfold Expr.strLit Expr.stringOfList
      rw [Expr.subst, Expr.charList_subst]; simp [Expr.subst]
    have hcl : Expr.instL (fun j => (⟦rls j⟧ : Level ℓ))
        (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str : Expr ζ ℓ₀ (m + c)) =
        Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str := by
      unfold Expr.strLit Expr.stringOfList
      change (((Expr.const ηOfList ![]).app (Expr.charList ηNat ηList ηChar ηOfNat str.toList)) : Expr ζ ℓ₀ (m + c)){fun j => (⟦rls j⟧ : Level ℓ)} = _
      rw [Expr.instL_app, Expr.charList_instL]
      simp [InstLevel.inst, Expr.instL, Fin.fun_vecEmpty]
    rw [hcl, hsub, hsub, hsub]
    rwa [hsub] at ht₁
  | .proj _ _ _ _ _, _ =>
    simp [KExpr.noProj] at hnoProj
  | .app ff fa, .app hf ha =>
    unfold KExpr.instSubst at he₁
    cases he₁ with | app hf₁ ha₁ =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
    simp only [Expr.instL, Expr.subst] at ht₁ ⊢
    have ⟨_, _, hf₁', ha₁', hT₁⟩ := ht₁.app_inv
    have hfg := instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.1 hf
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hf₁ hρ hbase hf₁'
    have hab := instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.2 ha
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ ha₁ hρ hbase ha₁'
    have ⟨_, hpi⟩ := hf₁'.regular
    have ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := hpi.forallE_inv
    exact hT₁.symm.conv (Defeq.appDF ht ht' hfg hab (ht'.inst_congr hab))
  | .lam ft fb, .lam ht hb =>
    unfold KExpr.instSubst at he₁
    cases he₁ with | @lam _ _ _ t₁' _ ht₁d hb₁d =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
    simp only [Expr.instL, Expr.subst] at ht₁ ⊢
    have ⟨_, hb₁', hchain₁⟩ := ht₁.lam_inv hΓ
    have ⟨_, hpi₁⟩ := hchain₁.right
    have ⟨ht₁'@⟨_, ht₁''⟩, _⟩ := hpi₁.forallE_inv
    have hD := instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.1 ht
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ ht₁d hρ hbase ht₁''
    have hΓ' : E[Γ.snoc (t₁'.subst ρ₁)] ⊢ ok := hΓ.snoc ht₁'
    obtain ⟨hkn, Δ₀, hΓeq, hρ₂base⟩ := hbase
    have hbase' : ∃ (hkn' : k ≤ n + 1) (Δ₀' : Ctx ζ ℓ k (n + 1)),
        Γ.snoc (t₁'.subst ρ₁) = Γ₀ ++ Δ₀' ∧ ∀ v : Var k, ρ₂.lift (Ren.wkN (c + 1) v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn'⟩ :=
      ⟨Nat.le_succ_of_le hkn, Δ₀.snoc (t₁'.subst ρ₁), by rw [hΓeq]; rfl, fun v => by
        change ρ₂.lift ((Ren.wkN c v).castSucc) = _
        rw [Subst.lift_castSucc, hρ₂base v]
        simp [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, Nat.lt_of_lt_of_le v.isLt hkn]⟩
    have hB := instSubst_defeq_of_left_typed (c := c + 1) hE hfls hdfls hsubs hdsubs hnoProj.2 hb
      (fun i hm => hσ₀Ty i (by
        have h : (Ren.wkN c i).castSucc = Ren.wkN (c + 1) i := rfl
        simp [Expr.mentions, h, hm]))
      hΓ' hb₁d (instSubst_noProj_lift_hρ hρ) hbase' hb₁'
    have ⟨_, htb⟩ := hb₁'.regular
    exact hchain₁.symm.conv (Defeq.lamDF hD htb (Defeq.snocConv hD htb) hB (Defeq.snocConv hD hB))
  | .forallE ft fb, .forallE ht hb =>
    unfold KExpr.instSubst at he₁
    cases he₁ with | @forallE _ _ _ t₁' _ ht₁d hb₁d =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
    simp only [Expr.instL, Expr.subst] at ht₁ ⊢
    have ⟨l₁, u₁, hD₁, hB₁, hT₁⟩ := Defeq.forallE_ty_inv ht₁
    have hD := instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.1 ht
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ ht₁d hρ hbase hD₁
    have hΓ' : E[Γ.snoc (t₁'.subst ρ₁)] ⊢ ok := hΓ.snoc ⟨_, hD₁⟩
    obtain ⟨hkn, Δ₀, hΓeq, hρ₂base⟩ := hbase
    have hbase' : ∃ (hkn' : k ≤ n + 1) (Δ₀' : Ctx ζ ℓ k (n + 1)),
        Γ.snoc (t₁'.subst ρ₁) = Γ₀ ++ Δ₀' ∧ ∀ v : Var k, ρ₂.lift (Ren.wkN (c + 1) v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn'⟩ :=
      ⟨Nat.le_succ_of_le hkn, Δ₀.snoc (t₁'.subst ρ₁), by rw [hΓeq]; rfl, fun v => by
        change ρ₂.lift ((Ren.wkN c v).castSucc) = _
        rw [Subst.lift_castSucc, hρ₂base v]
        simp [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, Nat.lt_of_lt_of_le v.isLt hkn]⟩
    have hB := instSubst_defeq_of_left_typed (c := c + 1) hE hfls hdfls hsubs hdsubs hnoProj.2 hb
      (fun i hm => hσ₀Ty i (by
        have h : (Ren.wkN c i).castSucc = Ren.wkN (c + 1) i := rfl
        simp [Expr.mentions, h, hm]))
      hΓ' hb₁d (instSubst_noProj_lift_hρ hρ) hbase' hB₁
    exact hT₁.symm.conv (.forallEDF hD hB (Defeq.snocConv hD hB))
  | .letE ft fv fb, @KExpr.Denotes.letE _ _ _ _ _ _ _ _ v₀ b₀ ht hv hb =>
    unfold KExpr.instSubst at he₁
    cases he₁ with | @letE _ _ _ _ _ v₁ b₁ ht₁d hv₁d hb₁d =>
    simp only [KExpr.noProj, Bool.and_eq_true] at hnoProj
    simp only [Expr.instL, Expr.subst] at ht₁ ⊢
    have ⟨B₁, ⟨_, hty₁⟩, hval₁, hinst₁, hA₁⟩ := Defeq.letE_inv ht₁ hΓ
    have hty := instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.1.1 ht
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ ht₁d hρ hbase hty₁
    have hval := instSubst_defeq_of_left_typed hE hfls hdfls hsubs hdsubs hnoProj.1.2 hv
      (fun i hm => hσ₀Ty i (by simp [Expr.mentions, hm])) hΓ hv₁d hρ hbase hval₁
    set ev₁ := v₁.subst ρ₁
    set ev₂ := ((v₀.instL fun j => ⟦rls j⟧).subst (σ₀.liftN c)).subst ρ₂
    have hρ' : ∀ (p : Nat) (hnp : n ≤ p) (Δ : Ctx ζ ℓ n p), E[Γ ++ Δ] ⊢ ok →
        ∀ (v : Var (k + c + 1)) (U : Expr ζ ℓ p),
          E[Γ ++ Δ] ⊢ Expr.wkLE hnp ((Subst.extend ρ₁ ev₁) v) : U →
          E[Γ ++ Δ] ⊢ Expr.wkLE hnp ((Subst.extend ρ₁ ev₁) v) ≡ Expr.wkLE hnp ((Subst.extend ρ₂ ev₂) v) : U := by
      intro p hnp Δ hΓΔ v U hu₁
      cases v using Fin.lastCases with
      | last =>
        simp only [Subst.extend_last] at hu₁ ⊢
        exact Defeq.retype hE hΓΔ (Defeq.wkLE hnp Δ hval) hu₁
      | cast u =>
        simp only [Subst.extend_castSucc] at hu₁ ⊢
        exact hρ p hnp Δ hΓΔ u U hu₁
    obtain ⟨hkn, Δ₀, hΓeq, hρ₂base⟩ := hbase
    have hbase' : ∃ (hkn' : k ≤ n) (Δ₀' : Ctx ζ ℓ k n),
        Γ = Γ₀ ++ Δ₀' ∧ ∀ v : Var k, (Subst.extend ρ₂ ev₂) (Ren.wkN (c + 1) v) = .var ⟨v.val, Nat.lt_of_lt_of_le v.isLt hkn'⟩ :=
      ⟨hkn, Δ₀, hΓeq, fun v => by
        change (Subst.extend ρ₂ ev₂) ((Ren.wkN c v).castSucc) = _
        rw [Subst.extend_castSucc, hρ₂base v]⟩
    have hinst₁' : E[Γ] ⊢ b₁.subst (Subst.extend ρ₁ ev₁) : B₁ := by
      simpa [Expr.inst_subst_lift] using hinst₁
    have hbody := instSubst_defeq_of_left_typed (c := c + 1) hE hfls hdfls hsubs hdsubs hnoProj.2 hb
      (fun i hm => hσ₀Ty i (by
        have h : (Ren.wkN c i).castSucc = Ren.wkN (c + 1) i := rfl
        simp [Expr.mentions, h, hm]))
      hΓ hb₁d hρ' hbase' hinst₁'
    have hzeta₁ := WHRed.zeta_defeq hE hΓ ht₁
    have hbody' : E[Γ] ⊢ (b₁.subst ρ₁.lift).inst ev₁ ≡
        ((((b₀.instL fun j => ⟦rls j⟧).subst (σ₀.liftN (c + 1))).subst ρ₂.lift)).inst ev₂ : T := by
      rw [Expr.inst_subst_lift, Expr.inst_subst_lift]
      exact hA₁.symm.conv hbody
    have hval₂ := Defeq.defeqDF hty hval.right
    have ⟨_, hTsort⟩ := hbody'.right.regular
    have hzeta₂ := Defeq.zeta hty.right hval₂ hTsort hbody'.right
    exact hzeta₁.trans (hbody'.trans hzeta₂.symm)

private theorem checkGenericProj_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ}
    {ℓ : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)} {ηU : Head ζ (.inductive PUnit.sig)}
    {kI : KInductive} {pu p : Nat} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {hi : IsEmpty (Fin (ι.nindices s))} {fls : Array FLevel} {rls : Fin ι.nlevels → RawLevel ℓ}
    {kc : KCtor}
    (hE : EnvWF E) (hka : ka.Valid E)
    (hpuPos : ka.punitPos? = some pu)
    (hluU : ζ.lookup pu = some ⟨.inductive PUnit.sig, ηU⟩)
    (hlu : ζ.lookup p = some ⟨.inductive ι, η⟩)
    (hden : KInductive.Denotes E η kI (E.get η).block)
    (hcUnique : ∀ d : Fin (ι.nctors s), d = c)
    (hkc : kc = (kI.ctors[s.val]'(hden.ctorsSize.symm ▸ s.isLt))[c.val]'((hden.ctorsRow s).symm ▸ c.isLt))
    (hls : fls.size = ι.nlevels)
    (hdls : ∀ j : Fin ι.nlevels, FLevel.Denotes (fls[j.val]'(hls.symm ▸ j.isLt)) (rls j)) :
    ∀ (fuel : Nat), (∀ m < fuel, FuelSound kE ka E ℓ m) →
      ∀ (fieldIdx : Fin (ι.ctors s c).nfields ⊕ Fin (ι.ctors s c).nrecFields),
        checkGenericProj kE ka ℓ fuel pu p s.val kI kc fls (Sum.map Fin.val Fin.val fieldIdx) = true →
        ∃ v : Level ℓ,
          GenericProjOK E η ηU s c hi (fun j => (⟦rls j⟧ : Level ℓ)) v fieldIdx ∧
          match fieldIdx with
          | .inl f => v = (((E.get η).block.ctors s c).ordinary f).level{fun j => (⟦rls j⟧ : Level ℓ)}
          | .inr _ => True := by
  have hpuBlk : (E.get ηU).block = PUnit.block := by
    obtain ⟨ηU', hluU', hblk⟩ := hka.punit pu hpuPos
    cases Option.some.inj (hluU.symm.trans hluU')
    exact hblk
  have hcden : KCtor.Denotes E η kc ((E.get η).block.ctors s c) := hkc ▸ hden.ctors s c
  have hnp : kI.params.size = ι.nparams := by have := hden.params.size; omega
  have hparamsWF : TeleWF E (fun _ => True) .nil ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}) := by
    simpa using (hE.inductiveWF η).params.instLevel (Q := fun _ => True) (fun j => (⟦rls j⟧ : Level ℓ)) fun _ => trivial
  have hΓ₀ : E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}] ⊢ ok := by
    simpa using hparamsWF.appendCtxWF (Γ := .nil) .nil
  have hps₀ : ∀ p : Fin ι.nparams, E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}] ⊢
      (Subst.id : Subst ζ ℓ ι.nparams ι.nparams) p :
      (E.get η).block.paramType (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id p := fun p => by
    have hvar := hΓ₀.var p
    rw [← Ctx.get_instL] at hvar
    rw [← Inductive.paramType_eq_get_subst, Expr.subst_id]
    exact hvar
  have hind₀ : E[(E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}] ⊢
      .ind η s (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id hi.elim :
      .sort (E.get η).block.level{fun j => (⟦rls j⟧ : Level ℓ)} :=
    .indDF hps₀ hi.elim
  let Γ₁ : Ctx ζ ℓ 0 (ι.nparams + 1) :=
    (E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)}.snoc
      (.ind η s (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id hi.elim)
  have hΓ₁ : E[Γ₁] ⊢ ok := hΓ₀.snoc ⟨_, hind₀⟩
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp [checkGenericProj] at h
  | succ fuel ihF =>
    intro ihAll fieldIdx hchk
    have ih := ihAll fuel (Nat.lt_succ_self fuel)
    have ihPrev : ∀ m < fuel, FuelSound kE ka E ℓ m := fun m hm => ihAll m (Nat.lt_succ_of_lt hm)
    unfold checkGenericProj at hchk
    dsimp only at hchk
    have hsplitIte : ∀ (b r : Bool), (if b = true then true else r) = true → b = true ∨ r = true := by
      intro b r h; cases b <;> simp at h ⊢; exact h
    rcases hsplitIte _ _ hchk with hfast | hchk
    · cases fieldIdx with
      | inr r => simp at hfast
      | inl f =>
        have hf_lt : f.val < kc.ordinary.size := by rw [hcden.ordinarySize]; exact f.isLt
        simp only [Sum.map_inl, hf_lt, ↓reduceIte, List.all_eq_true, List.mem_range] at hfast
        have hRA : ∀ j : Fin (ι.ctors s c).nfields, j.val ≤ f.val →
            (E.get η).block.RecAllowed (fun k => (⟦rls k⟧ : Level ℓ))
              (((E.get η).block.ctors s c).ordinary j).level{fun k => (⟦rls k⟧ : Level ℓ)} := by
          intro j hj
          have h1 := hfast j.val (by omega)
          have hj_lt : j.val < kc.ordinary.size := by rw [hcden.ordinarySize]; exact j.isLt
          rw [Array.getElem?_eq_getElem hj_lt] at h1
          obtain ⟨rlj, hrlj, hljEq⟩ := (hcden.ordinary j).level
          have hinst := hrlj.inst hls hdls
          have hrec := KInductive.recAllowed_sound hden hls hdls hinst h1
          have hlvEq : (((E.get η).block.ctors s c).ordinary j).level{fun k => (⟦rls k⟧ : Level ℓ)} =
              ⟦rlj.inst rls⟧ := by
            rw [← hljEq]; exact level_inst_mk _ rlj
          rwa [hlvEq]
        exact ⟨_, GenericProjOK.of_allRecAllowed hE hpuBlk hcUnique f hRA, rfl⟩
    · have hbaseInfo : ∀ (baseTy : KExpr) (nf : Nat) (flExp? : Option FLevel),
          (match Sum.map Fin.val Fin.val fieldIdx with
            | .inl f => kc.ordinary[f]?.map fun fd => (fd.type, f, some (fd.level.inst fls))
            | .inr r => kc.recursive[r]?.map fun krf =>
                (kRecFieldTypeExpr p kI kc.ordinary.size krf, kc.ordinary.size, none)) =
          some (baseTy, nf, flExp?) →
          (if !baseTy.noProj then false
           else match kProjMotiveBody pu p s.val kI kc fls (Sum.map Fin.val Fin.val fieldIdx) with
           | none => false
           | some mb =>
             let earlierOk := (List.range nf).all fun j =>
               if baseTy.mentions (nf - 1 - j) then
                 checkGenericProj kE ka ℓ fuel pu p s.val kI kc fls (.inl j)
               else true
             if !earlierOk then false
             else match buildGenericParamsM (evalM kE ka ℓ fuel) fls kI.params Store.empty with
             | none => false
             | some (pAcc, st1) =>
               let np := kI.params.size
               if hlen : pAcc.length = np then
                 let vpsGen := Array.ofFn fun idx : Fin np => pAcc[np - 1 - idx.val]'(by omega)
                 let vmajGen := Val.neutral (.var np (.neutral (.ind p s.val fls vpsGen #[]) [])) []
                 let ρGen := VEnv.mk (FLevel.params ℓ) (vmajGen :: pAcc)
                 match inferM kE ka ℓ fuel (np + 1) mb ρGen st1 with
                 | none => false
                 | some (tmb, st2) =>
                   match whnfM kE ka ℓ fuel true (np + 1) tmb st2 with
                   | some (.sort v, _) =>
                     kI.recAllowed ℓ fls v &&
                       (match flExp? with | some flExp => kLevelEq ℓ v flExp | none => true)
                   | _ => false
               else false) = true →
          ∃ v : Level ℓ,
            GenericProjOK E η ηU s c hi (fun j => (⟦rls j⟧ : Level ℓ)) v fieldIdx ∧
            match fieldIdx with
            | .inl f => v = (((E.get η).block.ctors s c).ordinary f).level{fun j => (⟦rls j⟧ : Level ℓ)}
            | .inr _ => True := by
        intro baseTy nf flExp? hbi hstep
        by_cases hnpB : baseTy.noProj = true
        · simp only [hnpB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hmb : kProjMotiveBody pu p s.val kI kc fls (Sum.map Fin.val Fin.val fieldIdx) with
          | none => rw [hmb] at hstep; cases hstep
          | some mb =>
            rw [hmb] at hstep; dsimp only at hstep
            set earlierOk := (List.range nf).all fun j =>
              if baseTy.mentions (nf - 1 - j) then
                checkGenericProj kE ka ℓ fuel pu p s.val kI kc fls (.inl j)
              else true
            by_cases hearlB : earlierOk = true
            · simp only [hearlB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
              split at hstep
              · cases hstep
              · rename_i pAcc st1 hbuild
                split at hstep
                · rename_i hlenP
                  split at hstep
                  · cases hstep
                  · rename_i tmb st2 hinf
                    split at hstep
                    ·   rename_i flV st3 hwh
                        simp only [Bool.and_eq_true] at hstep
                        obtain ⟨hrecB, hflExpB⟩ := hstep
                        -- 1. Build `Γ₁` env rep from `buildGenericParamsM_sound`
                        obtain ⟨hst1, hpAccLen, hρ0⟩ :=
                          buildGenericParamsM_sound hE ih (StoreInv.empty E ℓ) hden hls hdls hbuild
                        have hρ0_acc : ∀ (idx : Nat) (hidx : idx < ι.nparams),
                            Val.Rep E ((E.get η).block.params{fun j => (⟦rls j⟧ : Level ℓ)})
                              (pAcc[idx]'(by omega)) (.var ⟨ι.nparams - 1 - idx, by omega⟩) := by
                          cases hρ0 with | mk _ _ _ hd => exact hd
                        let vpsGen := Array.ofFn fun idx : Fin kI.params.size => pAcc[kI.params.size - 1 - idx.val]'(by omega)
                        let vmajGen := Val.neutral (.var kI.params.size (.neutral (.ind p s.val fls vpsGen #[]) [])) []
                        let ρGen := VEnv.mk (FLevel.params ℓ) (vmajGen :: pAcc)
                        have hvpsRep : ∀ q : Fin ι.nparams,
                            Val.Rep E Γ₁ (vpsGen[q.val]'(by simp [vpsGen, hnp]))
                              (((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk) := by
                          intro q
                          simp only [vpsGen, Array.getElem_ofFn]
                          have h1 := (hρ0_acc (kI.params.size - 1 - q.val) (by omega)).wk
                            (.ind η s (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id hi.elim)
                          have hfin : (⟨ι.nparams - 1 - (kI.params.size - 1 - q.val), by omega⟩ : Var ι.nparams) = q :=
                            Fin.ext (by simp; omega)
                          simpa [Γ₁, hfin, Subst.id] using h1
                        have hindTyRep : Val.Rep E Γ₁ (.neutral (.ind p s.val fls vpsGen #[]) [])
                            ((Expr.ind η s (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id hi.elim).wk) := by
                          have hwkInd : (Expr.ind η s (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id hi.elim).wk =
                              .ind η s (fun j => (⟦rls j⟧ : Level ℓ))
                                (fun q => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk) hi.elim := by
                            simp only [Expr.wk, Expr.wkFrom, Expr.rename]
                            congr 1; exact funext fun i => hi.elim i
                          rw [hwkInd]
                          exact .neutral (sp' := [])
                            (.ind s.isLt hlu hls hdls (by simp [vpsGen, hnp]) hvpsRep
                              (by
                                cases h : ι.nindices ⟨s.val, s.isLt⟩ with
                                | zero => rfl
                                | succ k => exact False.elim (hi.elim ⟨0, by simp [h]⟩))
                              (fun i => hi.elim i))
                            rfl (fun _ hi' => absurd hi' (by simp))
                        have hvmajRep : Val.Rep E Γ₁ vmajGen (.var (Fin.last ι.nparams)) := by
                          have hlast : Γ₁.get (Fin.last ι.nparams) =
                              (Expr.ind η s (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id hi.elim).wk :=
                            Ctx.get_last _ _
                          have hty : E[Γ₁] ⊢ Γ₁.get (Fin.last ι.nparams) ≡
                              (Expr.ind η s (fun j => (⟦rls j⟧ : Level ℓ)) Subst.id hi.elim).wk typ := by
                            rw [hlast]; exact .ofDefEq (hind₀.wk _)
                          have hv : Val.Rep E Γ₁ (.neutral (.var ι.nparams (.neutral (.ind p s.val fls vpsGen #[]) [])) [])
                              (.var ⟨ι.nparams, Nat.lt_succ_self _⟩) :=
                            .neutral (sp' := []) (.var (Nat.lt_succ_self _) hindTyRep hty)
                              rfl (fun _ hi' => absurd hi' (by simp))
                          simpa [vmajGen, hnp, Fin.last] using hv
                        have hρGen : EnvRep E Γ₁ ρGen RawLevel.param Subst.id := by
                          refine .mk (by simp [FLevel.params]) (fun j => FLevel.denotes_params j)
                            (by simp [hpAccLen]) fun idx hidx => ?_
                          cases idx with
                          | zero =>
                            have hfin : (⟨ι.nparams + 1 - 1 - 0, by omega⟩ : Var (ι.nparams + 1)) = Fin.last ι.nparams :=
                              Fin.ext (by simp)
                            simpa [ρGen, Subst.id, hfin, Fin.last] using hvmajRep
                          | succ j =>
                            have hj : j < ι.nparams := by omega
                            have h1 := (hρ0_acc j hj).wk (.ind η s (fun k => (⟦rls k⟧ : Level ℓ)) Subst.id hi.elim)
                            have hlt : ι.nparams - 1 - j < ι.nparams := by omega
                            have hfin : (⟨ι.nparams - 1 - j, by omega⟩ : Var (ι.nparams + 1)) =
                                ⟨ι.nparams - (j + 1), by omega⟩ := Fin.ext (by simp; omega)
                            simpa [Γ₁, ρGen, Subst.id, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, hlt, hfin] using h1
                        -- 2. Apply `ih.infer` and `ih.whnf` to `mb`
                        have hinf' : inferM kE ka ℓ fuel (ι.nparams + 1) mb ρGen st1 = some (tmb, st2) := by
                          simpa only [ρGen, vmajGen, vpsGen, hnp] using hinf
                        have hwh' : whnfM kE ka ℓ fuel true (ι.nparams + 1) tmb st2 = some (.sort flV, st3) := by
                          simpa only [hnp] using hwh
                        have hst2 := ih.infer_inv hst1 hinf'
                        obtain ⟨mb', Tmb, hmbDen', htmbRep, hmbTy⟩ :=
                          ih.infer hst1 hΓ₁ hρGen (fun v => ⟨_, hΓ₁.var v⟩) rfl (fun _ => rfl) ⟨id, fun _ => rfl⟩ hinf'
                        obtain ⟨rTmb, hrTmb, hdefTmb⟩ :=
                          ih.whnf hst2 hΓ₁ htmbRep ⟨_, hmbTy.regular.choose_spec⟩ hwh'
                        cases hrTmb with | sort hflV =>
                        rename_i rlV
                        have hmbSort : E[Γ₁] ⊢ mb' : .sort ⟦rlV⟧ := by
                          have h0 := (TypeEq.ofDefEq (hdefTmb _ hmbTy.regular.choose_spec)).conv hmbTy
                          rw [Expr.subst_id] at h0
                          have hpar : (fun j : Param ℓ => (⟦RawLevel.param j⟧ : Level ℓ)) =
                              (Level.param : Param ℓ → Level ℓ) := funext fun _ => rfl
                          rw [hpar] at h0
                          have hid : Expr.instL (Level.param : Param ℓ → Level ℓ) mb' = mb' := Expr.instL_param mb'
                          rwa [hid] at h0
                        have hrecAllow : (E.get η).block.RecAllowed (fun j => (⟦rls j⟧ : Level ℓ)) ⟦rlV⟧ :=
                          KInductive.recAllowed_sound hden hls hdls hflV hrecB
                        -- 3. Establish `hearlier` and upgrade `hmbSort` to `canonicalProjMotive` via `instSubst_defeq_of_left_typed`
                        have hvarLast : KExpr.Denotes E ℓ (ι.nparams + 1) (.bvar 0) (.var (Fin.last ι.nparams)) := by
                          have hfin : (Fin.last ι.nparams : Var (ι.nparams + 1)) = ⟨ι.nparams + 1 - 1 - 0, by omega⟩ :=
                            Fin.ext (by simp)
                          rw [hfin]; exact .bvar (by omega)
                        have hpsDen : ∀ q : Fin ι.nparams,
                            KExpr.Denotes E ℓ (ι.nparams + 1) (.bvar (kI.params.size - q.val))
                              ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk := by
                          intro q
                          have hwk : ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk =
                              .var ⟨ι.nparams + 1 - 1 - (kI.params.size - q.val), by omega⟩ := by
                            simp only [Subst.id, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]
                            congr 1; apply Fin.ext; simp; omega
                          rw [hwk]; exact .bvar (by omega)
                        have hpsTy₁ : ∀ q : Fin ι.nparams, ∃ U, E[Γ₁] ⊢ ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk : U := by
                          intro q
                          exact ⟨_, (hps₀ q).wk _⟩
                        cases fieldIdx with
                        | inl f =>
                          have hf_lt : f.val < kc.ordinary.size := by rw [hcden.ordinarySize]; exact f.isLt
                          simp only [Sum.map_inl, Array.getElem?_eq_getElem hf_lt, Option.map_some,
                            Option.some.injEq, Prod.mk.injEq] at hbi
                          obtain ⟨rfl, rfl, rfl⟩ := hbi
                          have hfdDen := (hcden.ordinary f).type
                          have hearlier : ∀ (j : Fin (ι.ctors s c).nfields) (_ : j.val < f.val),
                              ((((E.get η).block.ctors s c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩ = true) →
                              GenericProjOK E η ηU s c hi (fun k => (⟦rls k⟧ : Level ℓ))
                                (((E.get η).block.ctors s c).ordinary j).level{fun k => (⟦rls k⟧ : Level ℓ)} (.inl j) := by
                            intro j hj hment
                            have hmentK : kc.ordinary[f.val].type.mentions (f.val - 1 - j.val) = true := by
                              have hm := KExpr.mentions_denotes hnpB hfdDen (show f.val - 1 - j.val < ι.nparams + f.val by omega)
                              have hfin : (⟨ι.nparams + f.val - 1 - (f.val - 1 - j.val), by omega⟩ : Var (ι.nparams + f.val)) =
                                  ⟨ι.nparams + j.val, by omega⟩ := Fin.ext (by simp; omega)
                              rw [hfin] at hm; exact hm.trans hment
                            have hall := List.all_eq_true.mp hearlB j.val (List.mem_range.mpr hj)
                            simp only [hmentK, ↓reduceIte] at hall
                            obtain ⟨vj, hOKj, hvj⟩ := ihF ihPrev (.inl j) hall
                            rwa [hvj] at hOKj
                          -- Check `mb` equals the `instSubst` form
                          have hmbEq : mb = kc.ordinary[f.val].type.instSubst fls
                              ((Array.ofFn fun q : Fin kI.params.size => KExpr.bvar (kI.params.size - q.val)) ++
                                (Array.ofFn fun j : Fin f.val =>
                                  if kc.ordinary[f.val].type.mentions (f.val - 1 - j.val) then
                                    KExpr.proj pu p s.val (.inl j.val) (.bvar 0)
                                  else .bvar 0)) 0 := by
                            simp only [kProjMotiveBody, Sum.map_inl, Array.getElem?_eq_getElem hf_lt,
                              Option.map_some, Option.bind_some, hnpB, Bool.not_true, Bool.false_eq_true,
                              ↓reduceIte, Option.some.injEq] at hmb
                            exact hmb.symm
                          let subs := (Array.ofFn fun q : Fin kI.params.size => KExpr.bvar (kI.params.size - q.val)) ++
                            (Array.ofFn fun j : Fin f.val =>
                              if kc.ordinary[f.val].type.mentions (f.val - 1 - j.val) then
                                KExpr.proj pu p s.val (.inl j.val) (.bvar 0)
                              else .bvar 0)
                          let σ₀ : Subst ζ ℓ (ι.nparams + f.val) (ι.nparams + 1) :=
                            Fin.append (fun q => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk)
                              (fun j : Fin f.val =>
                                if (((E.get η).block.ctors s c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩ then
                                  canonicalProjTerm E η ηU s c hi (fun k => (⟦rls k⟧ : Level ℓ))
                                    (((E.get η).block.ctors s c).ordinary ⟨j.val, by omega⟩).level{fun k => (⟦rls k⟧ : Level ℓ)}
                                    (fun q => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk)
                                    (.inl ⟨j.val, by omega⟩) (.var (Fin.last ι.nparams))
                                else .var (Fin.last ι.nparams))
                          have hsubsSz : subs.size = ι.nparams + f.val := by simp [subs, hnp]
                          have hdsubs : ∀ i : Fin (ι.nparams + f.val),
                              KExpr.Denotes E ℓ (ι.nparams + 1) (subs[i.val]'(hsubsSz.symm ▸ i.isLt)) (σ₀ i) := by
                            intro i
                            cases i using Fin.addCases with
                            | left q =>
                              have hlt : q.val < (Array.ofFn fun q : Fin kI.params.size => KExpr.bvar (kI.params.size - q.val)).size := by
                                simp [hnp]
                              simp only [subs, σ₀, Fin.append_left, Fin.val_castAdd, Array.getElem_append_left hlt, Array.getElem_ofFn]
                              exact hpsDen q
                            | right j =>
                              have hge : (Array.ofFn fun q : Fin kI.params.size => KExpr.bvar (kI.params.size - q.val)).size ≤
                                  ι.nparams + j.val := by simp [hnp]
                              simp only [subs, σ₀, Fin.append_right, Fin.val_natAdd]
                              rw [Array.getElem_append_right hge]
                              simp only [Array.size_ofFn, hnp, Nat.add_sub_cancel_left, Array.getElem_ofFn]
                              have hmentEq : kc.ordinary[f.val].type.mentions (f.val - 1 - j.val) =
                                  (((E.get η).block.ctors s c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩ := by
                                have hm := KExpr.mentions_denotes hnpB hfdDen (show f.val - 1 - j.val < ι.nparams + f.val by omega)
                                have hfin : (⟨ι.nparams + f.val - 1 - (f.val - 1 - j.val), by omega⟩ : Var (ι.nparams + f.val)) =
                                    ⟨ι.nparams + j.val, by omega⟩ := Fin.ext (by simp; omega)
                                rwa [hfin] at hm
                              rw [hmentEq]
                              split
                              · rename_i hment
                                exact .proj s.isLt hi hluU hlu rfl (hearlier ⟨j.val, by omega⟩ j.isLt hment) hvarLast
                              · exact hvarLast
                          have hσ₀Ty : ∀ i : Fin (ι.nparams + f.val),
                              (((E.get η).block.ctors s c).ordinary f).type.mentions (Ren.wkN 0 i) = true →
                              ∃ U, E[Γ₁] ⊢ σ₀ i : U := by
                            intro i hm
                            have hm' : (((E.get η).block.ctors s c).ordinary f).type.mentions i = true := hm
                            cases i using Fin.addCases with
                            | left q => simpa [σ₀, Fin.append_left] using hpsTy₁ q
                            | right j =>
                              have hment : (((E.get η).block.ctors s c).ordinary f).type.mentions ⟨ι.nparams + j.val, by omega⟩ = true := by
                                simpa [Fin.natAdd] using hm'
                              simp only [σ₀, Fin.append_right, hment, ↓reduceIte]
                              exact ⟨_, (hearlier ⟨j.val, by omega⟩ j.isLt hment).generic_hasType hE⟩
                          have hcoh := instSubst_defeq_of_left_typed (c := 0) (Γ₀ := Γ₁)
                            hE hls hdls hsubsSz hdsubs hnpB hfdDen hσ₀Ty hΓ₁ (hmbEq ▸ hmbDen')
                            (fun _ _ _ _ _ _ hu => hu)
                            ⟨Nat.le_refl _, .nil, rfl, fun _ => rfl⟩
                            (by change E[Γ₁] ⊢ mb'.subst Subst.id : _; rw [Expr.subst_id]; exact hmbSort)
                          have hmotive : E[Γ₁] ⊢
                              canonicalProjMotive E η ηU s c hi (fun k => (⟦rls k⟧ : Level ℓ)) Subst.id (.inl f) : .sort ⟦rlV⟧ := by
                            rw [canonicalProjMotive, canonicalOrdProjMotive]
                            have hsid : ∀ (e : Expr ζ ℓ (ι.nparams + 1)), Expr.subst Expr.var e = e := Expr.subst_id
                            simpa [σ₀, Subst.liftN, InstLevel.inst, canonicalProjTerm, canonicalProjMotive, hsid] using hcoh.right
                          obtain ⟨rlF, hrlF, hlfEq⟩ := (hcden.ordinary f).level
                          have hvlEq : (⟦rlV⟧ : Level ℓ) =
                              (((E.get η).block.ctors s c).ordinary f).level{fun k => (⟦rls k⟧ : Level ℓ)} := by
                            have h1 := kLevelEq_sound hflExpB hflV (hrlF.inst hls hdls)
                            rw [h1, ← hlfEq]; exact (level_inst_mk _ rlF).symm
                          exact ⟨⟦rlV⟧, GenericProjOK.mk_of_earlier hE hpuBlk hcUnique hrecAllow hmotive hearlier, hvlEq⟩
                        | inr r =>
                          have hr_lt : r.val < kc.recursive.size := by rw [hcden.recursiveSize]; exact r.isLt
                          simp only [Sum.map_inr, Array.getElem?_eq_getElem hr_lt, Option.map_some,
                            Option.some.injEq, Prod.mk.injEq] at hbi
                          obtain ⟨rfl, rfl, rfl⟩ := hbi
                          have hordSz : kc.ordinary.size = (ι.ctors s c).nfields := hcden.ordinarySize
                          have hbaseDen : KExpr.Denotes E ι.nlevels (ι.nparams + (ι.ctors s c).nfields)
                              (kRecFieldTypeExpr p kI kc.ordinary.size kc.recursive[r.val])
                              (recFieldBaseType E η s c r) := by
                            rw [hordSz]
                            exact hkc ▸ kRecFieldTypeExpr_denotes_base hlu hden r
                          have hearlier : ∀ (j : Fin (ι.ctors s c).nfields),
                              ((recFieldBaseType E η s c r).mentions ⟨ι.nparams + j.val, by omega⟩ = true) →
                              GenericProjOK E η ηU s c hi (fun k => (⟦rls k⟧ : Level ℓ))
                                (((E.get η).block.ctors s c).ordinary j).level{fun k => (⟦rls k⟧ : Level ℓ)} (.inl j) := by
                            intro j hment
                            have hmentK : (kRecFieldTypeExpr p kI kc.ordinary.size kc.recursive[r.val]).mentions
                                (kc.ordinary.size - 1 - j.val) = true := by
                              have hm := KExpr.mentions_denotes hnpB hbaseDen
                                (show kc.ordinary.size - 1 - j.val < ι.nparams + (ι.ctors s c).nfields by omega)
                              have hfin : (⟨ι.nparams + (ι.ctors s c).nfields - 1 - (kc.ordinary.size - 1 - j.val), by omega⟩ :
                                  Var (ι.nparams + (ι.ctors s c).nfields)) = ⟨ι.nparams + j.val, by omega⟩ :=
                                Fin.ext (by simp; omega)
                              rw [hfin] at hm; exact hm.trans hment
                            have hall := List.all_eq_true.mp hearlB j.val (List.mem_range.mpr (by rw [hordSz]; exact j.isLt))
                            simp only [hmentK, ↓reduceIte] at hall
                            obtain ⟨vj, hOKj, hvj⟩ := ihF ihPrev (.inl j) hall
                            rwa [hvj] at hOKj
                          have hmbEq : mb = (kRecFieldTypeExpr p kI kc.ordinary.size kc.recursive[r.val]).instSubst fls
                              ((Array.ofFn fun q : Fin kI.params.size => KExpr.bvar (kI.params.size - q.val)) ++
                                (Array.ofFn fun j : Fin kc.ordinary.size =>
                                  if (kRecFieldTypeExpr p kI kc.ordinary.size kc.recursive[r.val]).mentions (kc.ordinary.size - 1 - j.val) then
                                    KExpr.proj pu p s.val (.inl j.val) (.bvar 0)
                                  else .bvar 0)) 0 := by
                            simp only [kProjMotiveBody, Sum.map_inr, Array.getElem?_eq_getElem hr_lt,
                              Option.map_some, Option.bind_some, hnpB, Bool.not_true, Bool.false_eq_true,
                              ↓reduceIte, Option.some.injEq] at hmb
                            exact hmb.symm
                          let subs := (Array.ofFn fun q : Fin kI.params.size => KExpr.bvar (kI.params.size - q.val)) ++
                            (Array.ofFn fun j : Fin kc.ordinary.size =>
                              if (kRecFieldTypeExpr p kI kc.ordinary.size kc.recursive[r.val]).mentions (kc.ordinary.size - 1 - j.val) then
                                KExpr.proj pu p s.val (.inl j.val) (.bvar 0)
                              else .bvar 0)
                          let σ₀ : Subst ζ ℓ (ι.nparams + (ι.ctors s c).nfields) (ι.nparams + 1) :=
                            Fin.append (fun q => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk)
                              (fun j : Fin (ι.ctors s c).nfields =>
                                if (recFieldBaseType E η s c r).mentions ⟨ι.nparams + j.val, by omega⟩ then
                                  canonicalProjTerm E η ηU s c hi (fun k => (⟦rls k⟧ : Level ℓ))
                                    (((E.get η).block.ctors s c).ordinary j).level{fun k => (⟦rls k⟧ : Level ℓ)}
                                    (fun q => ((Subst.id : Subst ζ ℓ ι.nparams ι.nparams) q).wk)
                                    (.inl j) (.var (Fin.last ι.nparams))
                                else .var (Fin.last ι.nparams))
                          have hsubsSz : subs.size = ι.nparams + (ι.ctors s c).nfields := by simp [subs, hnp, hordSz]
                          have hdsubs : ∀ i : Fin (ι.nparams + (ι.ctors s c).nfields),
                              KExpr.Denotes E ℓ (ι.nparams + 1) (subs[i.val]'(hsubsSz.symm ▸ i.isLt)) (σ₀ i) := by
                            intro i
                            cases i using Fin.addCases with
                            | left q =>
                              have hlt : q.val < (Array.ofFn fun q : Fin kI.params.size => KExpr.bvar (kI.params.size - q.val)).size := by
                                simp [hnp]
                              simp only [subs, σ₀, Fin.append_left, Fin.val_castAdd, Array.getElem_append_left hlt, Array.getElem_ofFn]
                              exact hpsDen q
                            | right j =>
                              have hge : (Array.ofFn fun q : Fin kI.params.size => KExpr.bvar (kI.params.size - q.val)).size ≤
                                  ι.nparams + j.val := by simp [hnp]
                              simp only [subs, σ₀, Fin.append_right, Fin.val_natAdd]
                              rw [Array.getElem_append_right hge]
                              simp only [Array.size_ofFn, hnp, Nat.add_sub_cancel_left, Array.getElem_ofFn]
                              have hmentEq : (kRecFieldTypeExpr p kI kc.ordinary.size kc.recursive[r.val]).mentions
                                  (kc.ordinary.size - 1 - j.val) =
                                  (recFieldBaseType E η s c r).mentions ⟨ι.nparams + j.val, by omega⟩ := by
                                have hm := KExpr.mentions_denotes hnpB hbaseDen
                                  (show kc.ordinary.size - 1 - j.val < ι.nparams + (ι.ctors s c).nfields by omega)
                                have hfin : (⟨ι.nparams + (ι.ctors s c).nfields - 1 - (kc.ordinary.size - 1 - j.val), by omega⟩ :
                                    Var (ι.nparams + (ι.ctors s c).nfields)) = ⟨ι.nparams + j.val, by omega⟩ :=
                                  Fin.ext (by simp; omega)
                                rwa [hfin] at hm
                              rw [hmentEq]
                              split
                              · rename_i hment
                                exact .proj s.isLt hi hluU hlu rfl (hearlier j hment) hvarLast
                              · exact hvarLast
                          have hσ₀Ty : ∀ i : Fin (ι.nparams + (ι.ctors s c).nfields),
                              (recFieldBaseType E η s c r).mentions (Ren.wkN 0 i) = true →
                              ∃ U, E[Γ₁] ⊢ σ₀ i : U := by
                            intro i hm
                            have hm' : (recFieldBaseType E η s c r).mentions i = true := hm
                            cases i using Fin.addCases with
                            | left q => simpa [σ₀, Fin.append_left] using hpsTy₁ q
                            | right j =>
                              have hment : (recFieldBaseType E η s c r).mentions ⟨ι.nparams + j.val, by omega⟩ = true := by
                                simpa [Fin.natAdd] using hm'
                              simp only [σ₀, Fin.append_right, hment, ↓reduceIte]
                              exact ⟨_, (hearlier j hment).generic_hasType hE⟩
                          have hcoh := instSubst_defeq_of_left_typed (c := 0) (Γ₀ := Γ₁)
                            hE hls hdls hsubsSz hdsubs hnpB hbaseDen hσ₀Ty hΓ₁ (hmbEq ▸ hmbDen')
                            (fun _ _ _ _ _ _ hu => hu)
                            ⟨Nat.le_refl _, .nil, rfl, fun _ => rfl⟩
                            (by change E[Γ₁] ⊢ mb'.subst Subst.id : _; rw [Expr.subst_id]; exact hmbSort)
                          have hmotive : E[Γ₁] ⊢
                              canonicalProjMotive E η ηU s c hi (fun k => (⟦rls k⟧ : Level ℓ)) Subst.id (.inr r) : .sort ⟦rlV⟧ := by
                            rw [canonicalProjMotive, canonicalRecProjMotive]
                            have hsid : ∀ (e : Expr ζ ℓ (ι.nparams + 1)), Expr.subst Expr.var e = e := Expr.subst_id
                            simpa [σ₀, Subst.liftN, InstLevel.inst, canonicalProjTerm, canonicalProjMotive, hsid] using hcoh.right
                          exact ⟨⟦rlV⟧, GenericProjOK.mk_of_earlier hE hpuBlk hcUnique hrecAllow hmotive hearlier, trivial⟩
                    · cases hstep
                · cases hstep
            · simp only [hearlB, Bool.not_false, ↓reduceIte] at hstep; cases hstep
        · simp only [hnpB, Bool.not_false, ↓reduceIte] at hstep; cases hstep
      cases fieldIdx with
      | inl f =>
        simp only [Sum.map_inl] at hchk
        split at hchk
        · cases hchk
        · rename_i baseTy nf flExp? hbi
          exact hbaseInfo baseTy nf flExp? (by simpa [Sum.map_inl] using hbi) hchk
      | inr r =>
        simp only [Sum.map_inr] at hchk
        split at hchk
        · cases hchk
        · rename_i baseTy nf flExp? hbi
          exact hbaseInfo baseTy nf flExp? (by simpa [Sum.map_inr] using hbi) hchk

set_option maxHeartbeats 1600000 in
-- Large case split across all KExpr term formers (ind, ctor, recr, quot*) in infer_step.
private theorem infer_step {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E)
    (ihAll : ∀ m ≤ fuel, FuelSound kE ka E ℓ m) :
    ∀ {d : Nat} {e : KExpr} {ρ : VEnv} {vt : Val} {st st' : Store},
      StoreInv E ℓ st →
      inferM kE ka ℓ (fuel + 1) d e ρ st = some (vt, st') →
      InferPost E ℓ d e ρ vt ∧ StoreInv E ℓ st' := by
  have ih := ihAll fuel (Nat.le_refl fuel)
  intro n e ρ vt_out st st_out hst hinf
  unfold inferM at hinf
  refine withCache_sound (Inv := StoreInv E ℓ) (Post := InferPost E ℓ n e ρ) hst
    (fun s v₀ hs hlu => hs.2.2.2.2.1 n e ρ v₀ hlu)
    (fun s v₀ hs hp => hs.insertInfer hp)
    ?_ ?_ hinf
  · -- Goal 1: `StoreInv` preservation on the core `inferM` body
    refine (?_ : StorePres (StoreInv E ℓ) _).pres; cases e <;> store_pres ih
  · -- Goal 2: semantic `InferPost` on the core `inferM` body
    intro vt st' hinf ℓ₀ k Γ ls σ hΓ hρ hσ hℓ hlsParam hsurj
    change ∃ (e' : Expr ζ ℓ₀ k) (T' : Expr ζ ℓ n),
      KExpr.Denotes E ℓ₀ k e e' ∧ Val.Rep E Γ vt T' ∧
      E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T'
    cases hρ with | @mk flsρ vsρ _ _ _ _ hρls hdρls hρvs hdρvs =>
    have hρ' : EnvRep E Γ (VEnv.mk flsρ vsρ) ls σ := .mk hρls hdρls hρvs hdρvs
    cases e with
    | bvar idx =>
      obtain ⟨v, hv, hinf⟩ := storeM_ofOption_bind_eq_some hinf
      dsimp only [VEnv.values] at hv
      have hlt : idx < k := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hv; cases hv
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hv
      subst hv
      have hrep := hdρvs idx hlt
      obtain ⟨T, hT, hty⟩ := ih.inferVal hst hΓ hrep (hσ ⟨k - 1 - idx, by omega⟩) hinf
      exact ⟨.var ⟨k - 1 - idx, by omega⟩, T, .bvar hlt, hT, by simpa [Expr.instL, Expr.subst] using hty⟩
    | sort fl =>
      obtain ⟨hv, hinf⟩ := storeM_guard_bind_eq_some hinf
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      dsimp only [VEnv.levels] at hv
      rw [hρls] at hv
      obtain ⟨rl, hrl⟩ := checkLevelValid_sound hv
      refine ⟨.sort ⟦rl⟧, .sort ⟦(rl.inst ls).succ⟧, .sort hrl,
        .sort (.succ (hrl.inst hρls hdρls)), ?_⟩
      simp only [Expr.instL, Expr.subst, level_inst_mk]
      exact Defeq.sortDF
    | const pos fls =>
      obtain ⟨p, hgc, hinf⟩ := storeM_ofOption_bind_eq_some hinf
      cases p with | mk nlevels ty =>
      obtain ⟨hv, hinf⟩ := storeM_guard_bind_eq_some hinf
      dsimp only [VEnv.levels] at hv
      simp only [Bool.and_eq_true, beq_iff_eq] at hv
      obtain ⟨hflsSz, hflsVal⟩ := hv
      rw [hρls] at hflsVal
      obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz hflsVal
      obtain ⟨kind, η, hlu, htyDen⟩ := hkE.getConst hgc
      have hρc : EnvRep E Γ (VEnv.mk (fls.map (·.inst flsρ)) []) (fun j => (rls j).inst ls) Fin.elim0 :=
        .mk (by simp [hflsSz]) (envRep_inst_levels hflsSz hdrls hρls hdρls) rfl (fun _ hi => absurd hi (by omega))
      obtain ⟨r, hr, hdefr⟩ := ih.eval hst hΓ htyDen hρc hinf
      have hwf := hE.constEntryWF η
      have ⟨u, hct⟩ := hwf.constType (Γ := Γ) (fun j => ⟦(rls j).inst ls⟧)
      have hsub : ((E.get η).constType.instL fun j => ⟦(rls j).inst ls⟧).subst (Fin.elim0 : Subst ζ ℓ 0 n) =
          ((E.get η).constType.instL fun j => ⟦(rls j).inst ls⟧).wkClosed :=
        Expr.subst_closed (n := n) _ (Fin.elim0 : Subst ζ ℓ 0 n)
      have hct_eq := hsub ▸ hdefr _ (hsub.symm ▸ hct)
      refine ⟨.const η (fun j => ⟦rls j⟧), r, .const hlu hflsSz hdrls, hr, ?_⟩
      simp only [Expr.instL, Expr.subst, level_mk_inst_fn]
      exact (TypeEq.ofDefEq hct_eq).conv (Defeq.constDF hct)
    | ind pos s fls ps is =>
      dsimp only at hinf
      cases hkI : kE[pos]? with
      | none => rw [hkI] at hinf; exact absurd hinf storeM_fail_ne_some
      | some ent =>
        rw [hkI] at hinf
        cases ent with
        | «inductive» kI =>
          obtain ⟨hv, hinf⟩ := storeM_guard_bind_eq_some hinf
          dsimp only [VEnv.levels] at hv
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          obtain ⟨hflsSz, hflsVal⟩ := hv
          rw [hρls] at hflsVal
          obtain ⟨ι, η, hlu, hden⟩ := hkE.getInd hkI
          have hflsSz' : fls.size = ι.nlevels := hflsSz.trans hden.nlevelsEq
          obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz' hflsVal
          obtain ⟨idxTele, hidx, hinf⟩ := storeM_ofOption_bind_eq_some hinf
          have hs : s < ι.nsorts := by
            have : s < kI.indices.size := by
              by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hidx; cases hidx
            rw [hden.indicesSize] at this; exact this
          rw [Array.getElem?_eq_getElem (by rw [hden.indicesSize]; exact hs), Option.some.injEq] at hidx
          subst hidx
          obtain ⟨vps, s1, hvps, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨vis, s2, hvis, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
          have hB := hE.inductiveWF η
          have hls' : ∀ j : Fin ι.nlevels,
              FLevel.Denotes ((fls.map (·.inst flsρ))[j.val]'(by simp [hflsSz'])) ((rls j).inst ls) :=
            envRep_inst_levels hflsSz' hdrls hρls hdρls
          have hinit0 : EnvRep E Γ (VEnv.mk (fls.map (·.inst flsρ)) []) (fun j => (rls j).inst ls) Fin.elim0 :=
            .mk (by simp [hflsSz']) hls' rfl (fun _ hi => absurd hi (by omega))
          obtain ⟨hs1, hpsSz, hvpsSz, ps', rps, hdps, hrps, hpsEq⟩ :=
            checkTele_sound_zero hE ih hst hΓ hρ' hσ hℓ hlsParam hsurj hB.params hinit0 hden.params hvps
          have hps_arg : ∀ p : Fin ι.nparams,
              E[Γ] ⊢ ((ps' p).instL fun j => ⟦ls j⟧).subst σ ≡ rps p :
                (E.get η).block.paramType (fun j => ⟦(rls j).inst ls⟧)
                  (fun q => ((ps' q).instL fun j => ⟦ls j⟧).subst σ) p :=
            fun p => hpsEq p
          have hrps_wf : E[Γ] ⊢ rps ⊣ (E.get η).block.params{fun j => ⟦(rls j).inst ls⟧} :=
            (Inductive.paramSubstEq (fun p => hB.paramType_conv p hps_arg)).left
          have hinitPs : EnvRep E Γ (VEnv.mk (fls.map (·.inst flsρ)) vps.toList.reverse)
              (fun j => (rls j).inst ls) rps :=
            envRep_init_params hinit0 hvpsSz hrps
          obtain ⟨_, hisSz, _, is', ris, hdis, _, hisEq⟩ :=
            checkTele_sound hE ih hs1 hΓ hρ' hσ hℓ hlsParam hsurj (hB.indices ⟨s, hs⟩) hinitPs hrps_wf (hden.indices ⟨s, hs⟩) hvis
          have his_arg : ∀ i : Fin (ι.nindices ⟨s, hs⟩),
              E[Γ] ⊢ ((is' i).instL fun j => ⟦ls j⟧).subst σ :
                (E.get η).block.indexType (fun j => ⟦(rls j).inst ls⟧) ⟨s, hs⟩
                  (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                  (fun j => ((is' j).instL fun j => ⟦ls j⟧).subst σ) i := by
            intro i
            have hi := (hisEq i).left
            have ⟨u, hty⟩ := hi.regular
            have hcongr : E[Γ] ⊢
                ((((E.get η).block.indices ⟨s, hs⟩).entry (Nat.le_add_right ι.nparams i.val) (by omega)).instL fun j => ⟦(rls j).inst ls⟧).subst
                  (Fin.append rps fun prev : Fin i.val =>
                    ((is' ⟨prev.val, by omega⟩).instL fun j => ⟦ls j⟧).subst σ) ≡
                (E.get η).block.indexType (fun j => ⟦(rls j).inst ls⟧) ⟨s, hs⟩
                  (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                  (fun j => ((is' j).instL fun j => ⟦ls j⟧).subst σ) i : .sort u := by
              unfold Inductive.indexType
              rw [← ctx_entry_eq_proj ((E.get η).block.indices ⟨s, hs⟩) i]
              refine Defeq.subst_congr_or_eq hE hΓ ?_ hty
              intro v
              cases v using Fin.addCases with
              | left p => exact .inr ⟨_, by simpa [Fin.append_left] using (hps_arg p).symm⟩
              | right q => exact .inl (by simp [Fin.append_right, Fin.castLE])
            exact (TypeEq.ofDefEq hcongr).conv hi
          obtain ⟨rlI, hrlI, heqI⟩ := hden.level
          have hrlI_inst : FLevel.Denotes (kI.level.inst (fls.map (·.inst flsρ))) (rlI.inst fun j => (rls j).inst ls) :=
            hrlI.inst (by simp [hflsSz']) hls'
          refine ⟨.ind η ⟨s, hs⟩ (fun j => ⟦rls j⟧) ps' is',
            .sort ⟦rlI.inst fun j => (rls j).inst ls⟧,
            .ind hs hlu hflsSz' hdrls hpsSz hdps hisSz hdis,
            .sort hrlI_inst, ?_⟩
          simp only [Expr.instL, Expr.subst, level_mk_inst_fn]
          have hlvEq : (E.get η).block.level{fun j => (⟦(rls j).inst ls⟧ : Level ℓ)} =
              (⟦rlI.inst fun j => (rls j).inst ls⟧ : Level ℓ) := by
            rw [← heqI]; exact level_inst_mk _ rlI
          rw [← hlvEq]
          exact Defeq.indDF (fun p => (hps_arg p).left) his_arg
        | _ => exact absurd hinf storeM_fail_ne_some
    | ctor pos s c fls ps fds recFds =>
      dsimp only at hinf
      cases hkI : kE[pos]? with
      | none => rw [hkI] at hinf; exact absurd hinf storeM_fail_ne_some
      | some ent =>
        rw [hkI] at hinf
        cases ent with
        | «inductive» kI =>
          obtain ⟨hv, hinf⟩ := storeM_guard_bind_eq_some hinf
          dsimp only [VEnv.levels] at hv
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          obtain ⟨hflsSz, hflsVal⟩ := hv
          rw [hρls] at hflsVal
          obtain ⟨ι, η, hlu, hden⟩ := hkE.getInd hkI
          have hflsSz' : fls.size = ι.nlevels := hflsSz.trans hden.nlevelsEq
          obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz' hflsVal
          obtain ⟨kc, hkc, hinf⟩ := storeM_ofOption_bind_eq_some hinf
          have hs : s < ι.nsorts := by
            by_contra hge
            have hnone : kI.ctors[s]? = none := Array.getElem?_eq_none (by rw [hden.ctorsSize]; omega)
            simp [hnone] at hkc
          have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hs
          rw [Array.getElem?_eq_getElem hs_lt, Option.bind_some] at hkc
          have hc : c < ι.nctors ⟨s, hs⟩ := by
            by_contra hge
            have hnone : kI.ctors[s][c]? = none := Array.getElem?_eq_none (by rw [hden.ctorsRow ⟨s, hs⟩]; omega)
            simp [hnone] at hkc
          have hc_lt : c < kI.ctors[s].size := by rw [hden.ctorsRow ⟨s, hs⟩]; exact hc
          rw [Array.getElem?_eq_getElem hc_lt, Option.some.injEq] at hkc
          subst hkc
          have hcden := hden.ctors ⟨s, hs⟩ ⟨c, hc⟩
          obtain ⟨vps, s1, hvps, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨vfds, s2, hvfds, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨hrecSz_b, hinf⟩ := storeM_guard_bind_eq_some hinf
          simp only [beq_iff_eq] at hrecSz_b
          have hrecSz : recFds.size = (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields := hrecSz_b.trans hcden.recursiveSize
          obtain ⟨_, s3, hcheckRec, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨vis, s4, hvis, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
          have hB := hE.inductiveWF η
          have hls' : ∀ j : Fin ι.nlevels,
              FLevel.Denotes ((fls.map (·.inst flsρ))[j.val]'(by simp [hflsSz'])) ((rls j).inst ls) :=
            envRep_inst_levels hflsSz' hdrls hρls hdρls
          have hinit0 : EnvRep E Γ (VEnv.mk (fls.map (·.inst flsρ)) []) (fun j => (rls j).inst ls) Fin.elim0 :=
            .mk (by simp [hflsSz']) hls' rfl (fun _ hi => absurd hi (by omega))
          obtain ⟨hs1, hpsSz, hvpsSz, ps', rps, hdps, hrps, hpsEq⟩ :=
            checkTele_sound_zero hE ih hst hΓ hρ' hσ hℓ hlsParam hsurj hB.params hinit0 hden.params hvps
          have hps_arg : ∀ p : Fin ι.nparams,
              E[Γ] ⊢ ((ps' p).instL fun j => ⟦ls j⟧).subst σ ≡ rps p :
                (E.get η).block.paramType (fun j => ⟦(rls j).inst ls⟧)
                  (fun q => ((ps' q).instL fun j => ⟦ls j⟧).subst σ) p :=
            fun p => hpsEq p
          have hrps_wf : E[Γ] ⊢ rps ⊣ (E.get η).block.params{fun j => ⟦(rls j).inst ls⟧} :=
            (Inductive.paramSubstEq (fun p => hB.paramType_conv p hps_arg)).left
          have hinitPs : EnvRep E Γ (VEnv.mk (fls.map (·.inst flsρ)) vps.toList.reverse)
              (fun j => (rls j).inst ls) rps :=
            envRep_init_params hinit0 hvpsSz hrps
          have hordDen : KTele.Denotes E ι.nlevels ι.nparams (ι.nparams + (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields)
              (kI.ctors[s][c].ordinary.map (·.type))
              (((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinaryTeleAux (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields le_rfl) :=
            ⟨by simp [hcden.ordinarySize], fun j hj => by
              simp only [Array.getElem_map]
              rw [ordinaryTeleAux_entry _ _ _ j (by omega)]
              exact (hcden.ordinary ⟨j, by omega⟩).type⟩
          obtain ⟨hs2, hfdsSz, hvfdsSz, fds', rfds, hdfds, hrfds, hfdsEq⟩ :=
            checkTele_sound hE ih hs1 hΓ hρ' hσ hℓ hlsParam hsurj
              (hB.ordinaryTeleAux ⟨s, hs⟩ ⟨c, hc⟩ (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields le_rfl)
              hinitPs hrps_wf hordDen hvfds
          have hfds_arg : ∀ f : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields,
              E[Γ] ⊢ ((fds' f).instL fun j => ⟦ls j⟧).subst σ ≡ rfds f :
                ((((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinary f).type.instL fun j => ⟦(rls j).inst ls⟧).subst
                  (Fin.append (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ) fun prev : Fin f.val =>
                    ((fds' (prev.castLE f.isLt.le)).instL fun j => ⟦ls j⟧).subst σ) := by
            intro f
            have hf := hfdsEq f
            rw [ordinaryTeleAux_entry _ _ _ f.val f.isLt] at hf
            have ⟨u, hty⟩ := hf.regular
            have hcongr : E[Γ] ⊢
                ((((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinary f).type.instL fun j => ⟦(rls j).inst ls⟧).subst
                  (Fin.append rps fun prev : Fin f.val =>
                    ((fds' ⟨prev.val, by omega⟩).instL fun j => ⟦ls j⟧).subst σ) ≡
                ((((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinary f).type.instL fun j => ⟦(rls j).inst ls⟧).subst
                  (Fin.append (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ) fun prev : Fin f.val =>
                    ((fds' (prev.castLE f.isLt.le)).instL fun j => ⟦ls j⟧).subst σ) : .sort u := by
              refine Defeq.subst_congr_or_eq hE hΓ ?_ hty
              intro v
              cases v using Fin.addCases with
              | left p => exact .inr ⟨_, by simpa [Fin.append_left] using (hps_arg p).symm⟩
              | right q => exact .inl (by simp [Fin.append_right, Fin.castLE])
            exact (TypeEq.ofDefEq hcongr).conv hf
          have hrfEnv : EnvRep E Γ (VEnv.mk (fls.map (·.inst flsρ)) (vfds.toList.reverse ++ vps.toList.reverse))
              (fun j => (rls j).inst ls) (Fin.append rps rfds) := by
            have h1 := envRep_append_prefix hinitPs hvfdsSz hrfds _ (Nat.le_refl _)
            have heq : vfds.extract 0 (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields = vfds := by
              apply Array.ext
              · simp [hvfdsSz]
              · intro j _ _; simp
            simpa [heq] using h1
          -- Check all recursive fields
          obtain ⟨hs3, hrecOutSz, hrecGet⟩ := mapMStore_eq_some hs2 (fun _ _ _ _ hi hf => by
            obtain ⟨_, _, hf⟩ := storeM_ofOption_bind_eq_some hf
            obtain ⟨_, sA, hA, hf⟩ := storeM_bind_eq_some hf
            obtain ⟨_, sB, hB, hf⟩ := storeM_bind_eq_some hf
            obtain ⟨sC, hC, hf⟩ := storeM_guardConv_bind_eq_some hf
            obtain ⟨_, rfl⟩ := storeM_pure_eq_some hf
            exact ih.conv_inv (ih.eval_inv (ih.infer_inv hi hA) hB) hC) hcheckRec
          have hallRec : ∀ f : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields,
              ∃ e' : Expr ζ ℓ₀ k,
                KExpr.Denotes E ℓ₀ k (recFds[f.val]'(hrecSz.symm ▸ f.isLt)) e' ∧
                E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ :
                  (((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).recursive f).instantiatedType
                    (E.get η).block η (fun j => ⟦(rls j).inst ls⟧)
                    (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                    (Fin.append (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                      (fun g => ((fds' g).instL fun j => ⟦ls j⟧).subst σ)) := by
            intro f
            have hf_lt : f.val < kI.ctors[s][c].recursive.size := by rw [hcden.recursiveSize]; exact f.isLt
            obtain ⟨sA, _, hsA, _, hstep_f⟩ := hrecGet f.val (by rw [Array.size_ofFn]; exact hf_lt)
              (by rw [hrecOutSz, Array.size_ofFn]; exact hf_lt)
            simp only [Array.getElem_ofFn] at hstep_f
            obtain ⟨arg, harg, hstep_f⟩ := storeM_ofOption_bind_eq_some hstep_f
            rw [Array.getElem?_eq_getElem (show f.val < recFds.size by rw [hrecSz]; exact f.isLt),
              Option.some.injEq] at harg
            subst harg
            obtain ⟨tArg, sB, htArg, hstep_f⟩ := storeM_bind_eq_some hstep_f
            obtain ⟨tExp, sC, htExp, hstep_f⟩ := storeM_bind_eq_some hstep_f
            obtain ⟨sD, hcf, _⟩ := storeM_guardConv_bind_eq_some hstep_f
            have hsB := ih.infer_inv hsA htArg
            have hsC := ih.eval_inv hsB htExp
            obtain ⟨rfE', hrfDen, hrfEq⟩ := kRecFieldTypeExpr_spec hlu hden f
              (fun j => ⟦(rls j).inst ls⟧) rps rfds
            have hrfDen' : KExpr.Denotes E ι.nlevels _
                (kRecFieldTypeExpr pos kI kI.ctors[s][c].ordinary.size kI.ctors[s][c].recursive[f.val]) rfE' := by
              simpa [hcden.ordinarySize] using hrfDen
            obtain ⟨e', Targ, heDen, htArgRep, heTy⟩ := ih.infer hsA hΓ hρ' hσ hℓ hlsParam hsurj htArg
            obtain ⟨rExp, hrExp, hdefExp⟩ := ih.eval hsB hΓ hrfDen' hrfEnv htExp
            have ⟨u, hrfCongr⟩ := hB.recursiveFieldExpr_congr ⟨s, hs⟩ ⟨c, hc⟩ f hps_arg hfds_arg
            have hExpEq := hdefExp (.sort u) (hrfEq.symm ▸ hrfCongr.right)
            have ⟨_, hTargSort⟩ := heTy.regular
            have hconvEq := ih.conv hsC hΓ htArgRep hrExp hTargSort hExpEq.right hcf
            refine ⟨e', heDen, ?_⟩
            have hty := ((TypeEq.ofDefEq hconvEq).trans
              ((TypeEq.ofDefEq hExpEq.symm).trans (.ofDefEq (hrfEq ▸ hrfCongr.symm)))).conv heTy
            rwa [Ctor.recursiveFieldExpr_eq] at hty
          choose recFds' hdrec hrecTy using hallRec
          obtain ⟨hvisSz, _, ris, hris, hdefis⟩ := eval_array_sound ih hs3 hΓ hcden.targetSize
            hcden.targetIndices hrfEnv hvis
          have hctorTy : E[Γ] ⊢ .ctor η ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦(rls j).inst ls⟧)
              (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
              (fun f => ((fds' f).instL fun j => ⟦ls j⟧).subst σ)
              (fun f => ((recFds' f).instL fun j => ⟦ls j⟧).subst σ) :
              .ind η ⟨s, hs⟩ (fun j => ⟦(rls j).inst ls⟧)
                (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                (((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦(rls j).inst ls⟧)
                  (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                  (fun f => ((fds' f).instL fun j => ⟦ls j⟧).subst σ)) :=
            Defeq.ctorDF (fun p => (hps_arg p).left) (fun f => (hfds_arg f).left) hrecTy
              (fun f => hB.ordinaryFieldExpr ⟨s, hs⟩ ⟨c, hc⟩ f (fun p => (hps_arg p).left) (fun g => (hfds_arg g).left))
              (fun f => (hB.recursiveFieldExpr_congr ⟨s, hs⟩ ⟨c, hc⟩ f (fun p => (hps_arg p).left) (fun g => (hfds_arg g).left)).choose_spec)
              (Defeq.indDF (fun p => (hps_arg p).left) fun i => hB.targetIndex_congr ⟨s, hs⟩ ⟨c, hc⟩ i (fun p => (hps_arg p).left) (fun g => (hfds_arg g).left))
          have htiEq : ∀ i : Fin (ι.nindices ⟨s, hs⟩),
              E[Γ] ⊢ ((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦(rls j).inst ls⟧)
                  (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                  (fun f => ((fds' f).instL fun j => ⟦ls j⟧).subst σ) i ≡ ris i :
                (E.get η).block.indexType (fun j => ⟦(rls j).inst ls⟧) ⟨s, hs⟩
                  (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                  (((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦(rls j).inst ls⟧)
                    (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                    (fun f => ((fds' f).instL fun j => ⟦ls j⟧).subst σ)) i := by
            intro i
            have hti1 := hB.targetIndex_congr ⟨s, hs⟩ ⟨c, hc⟩ i hps_arg hfds_arg
            exact hti1.trans (hdefis i _ hti1.right)
          have hindEq : E[Γ] ⊢
              .ind η ⟨s, hs⟩ (fun j => ⟦(rls j).inst ls⟧)
                (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                (((E.get η).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).targetIndex (fun j => ⟦(rls j).inst ls⟧)
                  (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                  (fun f => ((fds' f).instL fun j => ⟦ls j⟧).subst σ)) ≡
              .ind η ⟨s, hs⟩ (fun j => ⟦(rls j).inst ls⟧) rps ris :
              .sort (E.get η).block.level{fun j => ⟦(rls j).inst ls⟧} :=
            Defeq.indDF hps_arg htiEq
          refine ⟨.ctor η ⟨s, hs⟩ ⟨c, hc⟩ (fun j => ⟦rls j⟧) ps' fds' recFds',
            .ind η ⟨s, hs⟩ (fun j => ⟦(rls j).inst ls⟧) rps ris,
            .ctor hs hc hlu hflsSz' hdrls hpsSz hdps hfdsSz hdfds hrecSz hdrec,
            .neutral (sp' := []) (.ind hs hlu (by simp [hflsSz']) hls' hvpsSz hrps hvisSz hris)
              rfl (fun _ hi => absurd hi (by simp)), ?_⟩
          simp only [Expr.instL, Expr.subst, level_mk_inst_fn]
          exact (TypeEq.ofDefEq hindEq).conv hctorTy
        | _ => exact absurd hinf storeM_fail_ne_some
    | recr pos sNat fls fl ps ms mins is maj =>
      dsimp only at hinf
      cases hkI : kE[pos]? with
      | none => rw [hkI] at hinf; exact absurd hinf storeM_fail_ne_some
      | some ent =>
        rw [hkI] at hinf
        cases ent with
        | «inductive» kI =>
          obtain ⟨hv, hinf⟩ := storeM_guard_bind_eq_some hinf
          dsimp only [VEnv.levels] at hv
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          obtain ⟨⟨hflsSz, hflsVal⟩, hflVal⟩ := hv
          rw [hρls] at hflsVal hflVal
          obtain ⟨ι, η, hlu, hden⟩ := hkE.getInd hkI
          have hflsSz' : fls.size = ι.nlevels := hflsSz.trans hden.nlevelsEq
          obtain ⟨rls, hdrls⟩ := checkLevelsValid_sound hflsSz' hflsVal
          obtain ⟨rl, hdrl⟩ := checkLevelValid_sound hflVal
          obtain ⟨hal_b, hinf⟩ := storeM_guard_bind_eq_some hinf
          have hls' : ∀ j : Fin ι.nlevels,
              FLevel.Denotes ((fls.map (·.inst flsρ))[j.val]'(by simp [hflsSz'])) ((rls j).inst ls) :=
            envRep_inst_levels hflsSz' hdrls hρls hdρls
          have hl' : FLevel.Denotes (fl.inst flsρ) (rl.inst ls) := hdrl.inst hρls hdρls
          have hal : (E.get η).block.RecAllowed (fun j => ⟦(rls j).inst ls⟧) ⟦rl.inst ls⟧ :=
            KInductive.recAllowed_sound hden (by simp [hflsSz']) hls' hl' hal_b
          obtain ⟨vps, s1, hvps, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨hmsSz_b, hinf⟩ := storeM_guard_bind_eq_some hinf
          simp only [beq_iff_eq] at hmsSz_b
          have hmsSz : ms.size = ι.motiveCount := hmsSz_b.trans hden.motiveCount_eq
          obtain ⟨_, s2, hchkPM, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨_, s3, hchkAM, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨vms, s4, hvms, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨hminsSz_b, hinf⟩ := storeM_guard_bind_eq_some hinf
          simp only [beq_iff_eq] at hminsSz_b
          have hminsSz : mins.size = ι.minorCount := hminsSz_b.trans hden.minorCount_eq
          obtain ⟨_, s5, hchkPMin, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨_, s6, hchkAMin, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨pair, s7, htarget, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨vis, expectedMajTy⟩ := pair
          obtain ⟨tmaj, s8, htmaj, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨s9, hcmaj, hinf⟩ := storeM_guardConv_bind_eq_some hinf
          obtain ⟨vmaj, s10, hvmaj, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨motive, hmot, hinf⟩ := storeM_ofOption_bind_eq_some hinf
          obtain ⟨r1, s11, hr1, happ⟩ := storeM_bind_eq_some hinf
          have hB := hE.inductiveWF η
          -- 1. Parameters
          have hinit0 : EnvRep E Γ (VEnv.mk (fls.map (·.inst flsρ)) []) (fun j => (rls j).inst ls) Fin.elim0 :=
            .mk (by simp [hflsSz']) hls' rfl (fun _ hi => absurd hi (by omega))
          obtain ⟨hs1, hpsSz, hvpsSz, ps', rps, hdps, hrps, hpsEq⟩ :=
            checkTele_sound_zero hE ih hst hΓ hρ' hσ hℓ hlsParam hsurj hB.params hinit0 hden.params hvps
          have hps_arg : ∀ p : Fin ι.nparams,
              E[Γ] ⊢ ((ps' p).instL fun j => ⟦ls j⟧).subst σ ≡ rps p :
                (E.get η).block.paramType (fun j => ⟦(rls j).inst ls⟧)
                  (fun q => ((ps' q).instL fun j => ⟦ls j⟧).subst σ) p :=
            fun p => hpsEq p
          have hrps_wf : E[Γ] ⊢ rps ⊣ (E.get η).block.params{fun j => ⟦(rls j).inst ls⟧} :=
            (Inductive.paramSubstEq (fun p => hB.paramType_conv p hps_arg)).left
          have hinitPs : EnvRep E Γ (VEnv.mk (fls.map (·.inst flsρ)) vps.toList.reverse)
              (fun j => (rls j).inst ls) rps :=
            envRep_init_params hinit0 hvpsSz hrps
          -- 2. Motives (primary + auxiliary)
          obtain ⟨hs2, hPMsz, hPMget⟩ := mapMStore_eq_some hs1 (fun _ _ _ _ hi hf => by
            obtain ⟨_, _, hf⟩ := storeM_ofOption_bind_eq_some hf
            obtain ⟨_, _, hf⟩ := storeM_ofOption_bind_eq_some hf
            obtain ⟨_, sA, hA, hf⟩ := storeM_bind_eq_some hf
            obtain ⟨_, sB, hB', hf⟩ := storeM_bind_eq_some hf
            obtain ⟨sC, hC, hf⟩ := storeM_guardConv_bind_eq_some hf
            obtain ⟨_, rfl⟩ := storeM_pure_eq_some hf
            exact ih.conv_inv (ih.eval_inv (ih.infer_inv hi hA) hB') hC) hchkPM
          obtain ⟨hs3, hAMsz, hAMget⟩ := mapMStore_eq_some hs2 (fun a _ _ _ hi hf => by
            cases hkIa : kE[(kI.auxSorts[a]).containerPos]? with
            | none => rw [hkIa] at hf; exact absurd hf storeM_fail_ne_some
            | some entA =>
              rw [hkIa] at hf
              cases entA with
              | «inductive» kIa =>
                obtain ⟨_, _, hf⟩ := storeM_ofOption_bind_eq_some hf
                obtain ⟨_, sA, hA, hf⟩ := storeM_bind_eq_some hf
                obtain ⟨_, _, hf⟩ := storeM_ofOption_bind_eq_some hf
                obtain ⟨_, sB, hB', hf⟩ := storeM_bind_eq_some hf
                obtain ⟨_, sC, hC, hf⟩ := storeM_bind_eq_some hf
                obtain ⟨sD, hD, hf⟩ := storeM_guardConv_bind_eq_some hf
                obtain ⟨_, rfl⟩ := storeM_pure_eq_some hf
                have hsA := (StorePres.mapMStore fun _ => ih.eval_pres _ _).pres _ _ _ hi hA
                exact ih.conv_inv (ih.eval_inv (ih.infer_inv hsA hB') hC) hD
              | _ => exact absurd hf storeM_fail_ne_some) hchkAM
          have hallMs : ∀ t : ι.SortIdx,
              ∃ m' : Expr ζ ℓ₀ k,
                KExpr.Denotes E ℓ₀ k (ms[ι.motiveIdx t]'(hmsSz.symm ▸ ι.motiveIdx_lt t)) m' ∧
                E[Γ] ⊢ (m'.instL fun j => ⟦ls j⟧).subst σ :
                  E.allMotiveType η (fun j => ⟦(rls j).inst ls⟧)
                    (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ) ⟦rl.inst ls⟧ t := by
            intro t
            cases t with
            | inl s₀ =>
              have hs₀_lt : s₀.val < kI.nsorts := by rw [hden.nsorts_eq]; exact s₀.isLt
              obtain ⟨sA, _, hsA, _, hstep_m⟩ := hPMget s₀.val (by simp [hs₀_lt]) (by rw [hPMsz]; simp [hs₀_lt])
              simp only [Array.getElem_ofFn] at hstep_m
              obtain ⟨idxT, hidxT, hstep_m⟩ := storeM_ofOption_bind_eq_some hstep_m
              rw [Array.getElem?_eq_getElem (show s₀.val < kI.indices.size by rw [hden.indicesSize]; exact s₀.isLt),
                Option.some.injEq] at hidxT; subst hidxT
              obtain ⟨mE, hmE, hstep_m⟩ := storeM_ofOption_bind_eq_some hstep_m
              rw [Array.getElem?_eq_getElem (show s₀.val < ms.size by rw [hmsSz]; exact ι.motiveIdx_lt (.inl s₀)),
                Option.some.injEq] at hmE; subst hmE
              obtain ⟨tm, sB, htm, hstep_m⟩ := storeM_bind_eq_some hstep_m
              obtain ⟨exp, sC, hexp, hstep_m⟩ := storeM_bind_eq_some hstep_m
              obtain ⟨sD, hcm, _⟩ := storeM_guardConv_bind_eq_some hstep_m
              have hsB := ih.infer_inv hsA htm
              have hsC := ih.eval_inv hsB hexp
              obtain ⟨m', Tm, hmDen, htmRep, hmTy⟩ := ih.infer hsA hΓ hρ' hσ hℓ hlsParam hsurj htm
              obtain ⟨mE', hmEDen, hmEEq⟩ := kMotiveTypeExpr_spec hlu hden s₀
                (fun j => ⟦(rls j).inst ls⟧) ⟦rl.inst ls⟧ rps
              have hmEnv : EnvRep E Γ
                  (VEnv.mk ((fls.map (·.inst flsρ)).push (fl.inst flsρ)) vps.toList.reverse)
                  (snocFn (fun j => (rls j).inst ls) (rl.inst ls)) rps := by
                cases hinitPs with | mk h1 h2 h3 h4 =>
                exact .mk (by simp [h1]) (denotes_push_level h1 h2 hl') h3 h4
              obtain ⟨rExp, hrExp, hdefExp⟩ := ih.eval hsB hΓ hmEDen hmEnv hexp
              have hmCongr := hB.allMotiveType_congr (.inl s₀) hΓ hps_arg (l := ⟦rl.inst ls⟧)
              have ⟨u, hmSort⟩ := hmCongr.right
              have hs1' : (fun j => (⟦snocFn (fun i => (rls i).inst ls) (rl.inst ls) j⟧ : Level ℓ)) =
                  snocFn (fun j => ⟦(rls j).inst ls⟧) ⟦rl.inst ls⟧ := by
                funext j; cases j using Fin.lastCases <;> simp [snocFn]
              rw [hs1', hmEEq] at hdefExp
              have hExpEq := hdefExp (.sort u) (by simpa [Env.allMotiveType_inl] using hmSort)
              have ⟨_, hTmSort⟩ := hmTy.regular
              have hconvEq := ih.conv hsC hΓ htmRep hrExp hTmSort hExpEq.right hcm
              exact ⟨m', hmDen,
                ((TypeEq.ofDefEq hconvEq).trans ((TypeEq.ofDefEq hExpEq.symm).trans hmCongr.symm)).conv hmTy⟩
            | inr a =>
              have ha_lt : a.val < kI.nnested := by rw [hden.nnested_eq]; exact a.isLt
              obtain ⟨sA, _, hsA, _, hstep_m⟩ := hAMget a.val (by simp [ha_lt]) (by rw [hAMsz]; simp [ha_lt])
              simp only [Array.getElem_ofFn, Fin.getElem_fin] at hstep_m
              have hauxden := hden.auxSorts a
              obtain ⟨kIa, hkIa, hkIa_den⟩ := hkE.getInd_of_lookup hauxden.containerLookup
              simp only [hkIa] at hstep_m
              have hsA_lt : (kI.auxSorts[a.val]'(hden.auxSize.symm ▸ a.isLt)).sort < kIa.indices.size := by
                rw [hkIa_den.indicesSize, hauxden.sortEq]; exact ((E.get η).block.auxSorts a).sort.isLt
              have hmIdx_lt : kI.nsorts + a.val < ms.size := by
                rw [hmsSz, hden.nsorts_eq]; exact ι.motiveIdx_lt (.inr a)
              obtain ⟨idxT, hidxT, hstep_m⟩ := storeM_ofOption_bind_eq_some hstep_m
              rw [Array.getElem?_eq_getElem hsA_lt, Option.some.injEq] at hidxT; subst hidxT
              obtain ⟨vauxPs, sB, hvauxPs, hstep_m⟩ := storeM_bind_eq_some hstep_m
              obtain ⟨mE, hmE, hstep_m⟩ := storeM_ofOption_bind_eq_some hstep_m
              rw [Array.getElem?_eq_getElem hmIdx_lt, Option.some.injEq] at hmE; subst hmE
              obtain ⟨tm, sC, htm, hstep_m⟩ := storeM_bind_eq_some hstep_m
              obtain ⟨exp, sD, hexp, hstep_m⟩ := storeM_bind_eq_some hstep_m
              obtain ⟨sE, hcm, _⟩ := storeM_guardConv_bind_eq_some hstep_m
              obtain ⟨hvauxPsSz, hsB, rauxPs, hrauxPs, hdefAuxPs⟩ :=
                eval_array_sound ih hsA hΓ hauxden.paramsSize hauxden.params hinitPs hvauxPs
              have hsC := ih.infer_inv hsB htm
              have hsD := ih.eval_inv hsC hexp
              obtain ⟨m', Tm, hmDen, htmRep, hmTy⟩ := ih.infer hsB hΓ hρ' hσ hℓ hlsParam hsurj htm
              have hmDen' : KExpr.Denotes E ℓ₀ k (ms[ι.motiveIdx (.inr a)]'(hmsSz.symm ▸ ι.motiveIdx_lt (.inr a))) m' := by
                simpa [IndSig.motiveIdx, hden.nsorts_eq] using hmDen
              choose auxRls hauxRls hauxRlsEq using hauxden.levels
              have hauxLsDen : ∀ j : Fin ((E.get η).block.auxSorts a).containerSig.nlevels,
                  FLevel.Denotes (((kI.auxSorts[a.val]'(hden.auxSize.symm ▸ a.isLt)).levels.map
                    (·.inst (fls.map (·.inst flsρ))))[j.val]'(by simp [hauxden.levelsSize]))
                    ((auxRls j).inst fun i => (rls i).inst ls) :=
                envRep_inst_levels hauxden.levelsSize hauxRls (by simp [hflsSz']) hls'
              have hauxLsEq : (fun j => (⟦(auxRls j).inst fun i => (rls i).inst ls⟧ : Level ℓ)) =
                  (E.get η).block.auxLevels a (fun i => ⟦(rls i).inst ls⟧) := by
                funext j; dsimp only [Inductive.auxLevels]; rw [← hauxRlsEq j]; exact (level_inst_mk _ (auxRls j)).symm
              have hauxPs_eq : ∀ q : Fin ((E.get η).block.auxSorts a).containerSig.nparams,
                  E[Γ] ⊢ (E.get η).block.auxParams η a (fun i => ⟦(rls i).inst ls⟧) rps q ≡ rauxPs q :
                    (E.get ((E.get η).block.auxSorts a).head).block.paramType
                      ((E.get η).block.auxLevels a (fun i => ⟦(rls i).inst ls⟧))
                      ((E.get η).block.auxParams η a (fun i => ⟦(rls i).inst ls⟧) rps) q := by
                intro q
                have hty := hB.auxParams_typed a q (fun p => (hB.paramType_conv p hps_arg))
                exact hdefAuxPs q _ hty
              obtain ⟨mE', hmEDen, hmEEq⟩ := kMotiveTypeExpr_spec hauxden.containerLookup hkIa_den
                ((E.get η).block.auxSorts a).sort
                ((E.get η).block.auxLevels a (fun i => ⟦(rls i).inst ls⟧)) ⟦rl.inst ls⟧ rauxPs
              have hmEDen' : KExpr.Denotes E (((E.get η).block.auxSorts a).containerSig.nlevels + 1) _
                  (kMotiveTypeExpr (kI.auxSorts[a.val]'(hden.auxSize.symm ▸ a.isLt)).containerPos
                    (kI.auxSorts[a.val]'(hden.auxSize.symm ▸ a.isLt)).sort
                    kIa.nlevels kIa.params.size kIa.indices[(kI.auxSorts[a.val]'(hden.auxSize.symm ▸ a.isLt)).sort]) mE' := by
                simpa [hauxden.sortEq] using hmEDen
              have hmEnv : EnvRep E Γ
                  (VEnv.mk (((kI.auxSorts[a.val]'(hden.auxSize.symm ▸ a.isLt)).levels.map
                    (·.inst (fls.map (·.inst flsρ)))).push (fl.inst flsρ)) vauxPs.toList.reverse)
                  (snocFn (fun j => (auxRls j).inst fun i => (rls i).inst ls) (rl.inst ls)) rauxPs := by
                have h0 : EnvRep E Γ (VEnv.mk (((kI.auxSorts[a.val]'(hden.auxSize.symm ▸ a.isLt)).levels.map
                    (·.inst (fls.map (·.inst flsρ)))).push (fl.inst flsρ)) [])
                    (snocFn (fun j => (auxRls j).inst fun i => (rls i).inst ls) (rl.inst ls)) Fin.elim0 :=
                  .mk (by simp [hauxden.levelsSize])
                    (denotes_push_level (by simp [hauxden.levelsSize]) hauxLsDen hl')
                    rfl (fun _ hi => absurd hi (by omega))
                exact envRep_init_params h0 hvauxPsSz hrauxPs
              obtain ⟨rExp, hrExp, hdefExp⟩ := ih.eval hsC hΓ hmEDen' hmEnv hexp
              have hs1' : (fun j => (⟦snocFn (fun k => (auxRls k).inst fun i => (rls i).inst ls) (rl.inst ls) j⟧ : Level ℓ)) =
                  snocFn ((E.get η).block.auxLevels a (fun i => ⟦(rls i).inst ls⟧)) ⟦rl.inst ls⟧ := by
                funext j; cases j using Fin.lastCases with
                | last => simp [snocFn]
                | cast k => simp only [snocFn_castSucc]; exact congrFun hauxLsEq k
              rw [hs1', hmEEq] at hdefExp
              have hmCongr1 := hB.allMotiveType_congr (.inr a) hΓ hps_arg (l := ⟦rl.inst ls⟧)
              have hmCongr2 := by
                simpa [Env.allMotiveType_inl] using
                  (hB.auxInductiveWF a).allMotiveType_congr
                    (.inl ((E.get η).block.auxSorts a).sort) hΓ hauxPs_eq (l := ⟦rl.inst ls⟧)
              simp only [allMotiveType_inr_eq_motiveType] at hmCongr1
              have hmCongr := hmCongr1.trans hmCongr2
              have ⟨u, hmSort⟩ := hmCongr.right
              have hExpEq := hdefExp (.sort u) hmSort
              have ⟨_, hTmSort⟩ := hmTy.regular
              have hconvEq := ih.conv hsD hΓ htmRep hrExp hTmSort hExpEq.right hcm
              refine ⟨m', hmDen', ?_⟩
              have hres := ((TypeEq.ofDefEq hconvEq).trans ((TypeEq.ofDefEq hExpEq.symm).trans hmCongr.symm)).conv hmTy
              rwa [← allMotiveType_inr_eq_motiveType] at hres
          choose ms' hdms hmsTy using hallMs
          -- Evaluate motives `ms` → `vms`, `rms`
          obtain ⟨hs4, hvmsSz, hvmsGet⟩ := mapMStore_eq_some hs3 (fun _ _ _ _ hi hf => ih.eval_inv hi hf) hvms
          have hvmsSz' : vms.size = ι.motiveCount := hvmsSz.trans hmsSz
          have hallEvalMs : ∀ t : ι.SortIdx,
              ∃ r : Expr ζ ℓ n,
                Val.Rep E Γ (vms[ι.motiveIdx t]'(hvmsSz'.symm ▸ ι.motiveIdx_lt t)) r ∧
                E[Γ] ⊢ ((ms' t).instL fun j => ⟦ls j⟧).subst σ ≡ r :
                  E.allMotiveType η (fun j => ⟦(rls j).inst ls⟧)
                    (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ) ⟦rl.inst ls⟧ t := by
            intro t
            obtain ⟨sA, _, hsA, _, hevM⟩ := hvmsGet (ι.motiveIdx t) (hmsSz.symm ▸ ι.motiveIdx_lt t) (hvmsSz'.symm ▸ ι.motiveIdx_lt t)
            obtain ⟨r, hr, hdef⟩ := ih.eval hsA hΓ (hdms t) hρ' hevM
            exact ⟨r, hr, hdef _ (hmsTy t)⟩
          choose rms hrms hmsEq using hallEvalMs
          -- Build `caseEnv` representing `Fin.append (flattenMotives rms) rps`
          have hcaseEnv : EnvRep E Γ
              (VEnv.mk (fls.map (·.inst flsρ)) (vps.toList.reverse ++ vms.toList.reverse))
              (fun j => (rls j).inst ls) (Fin.append (flattenMotives rms) rps) := by
            refine .mk (by simp [hflsSz']) hls' (by simp [hvpsSz, hvmsSz']; omega) fun idx hidx => ?_
            by_cases hlt : idx < ι.nparams
            · rw [List.getElem_append_left (by simp only [List.length_reverse, Array.length_toList, hvpsSz]; exact hlt),
                List.getElem_reverse]
              simp only [Array.length_toList, hvpsSz, Array.getElem_toList]
              have hfin : (⟨ι.motiveCount + ι.nparams - 1 - idx, by omega⟩ : Var (ι.motiveCount + ι.nparams)) =
                  Fin.natAdd ι.motiveCount ⟨ι.nparams - 1 - idx, by omega⟩ := Fin.ext (by simp; omega)
              rw [hfin, Fin.append_right]
              exact hrps ⟨ι.nparams - 1 - idx, by omega⟩
            · rw [List.getElem_append_right (by simp only [List.length_reverse, Array.length_toList, hvpsSz]; omega),
                List.getElem_reverse]
              simp only [List.length_reverse, Array.length_toList, hvpsSz, hvmsSz', Array.getElem_toList]
              have hfin : (⟨ι.motiveCount + ι.nparams - 1 - idx, by omega⟩ : Var (ι.motiveCount + ι.nparams)) =
                  Fin.castAdd ι.nparams ⟨ι.motiveCount - 1 - (idx - ι.nparams), by omega⟩ := Fin.ext (by simp; omega)
              rw [hfin, Fin.append_left]
              have hmc : ι.motiveCount = ι.nsorts + ι.nnested := rfl
              let mIdx := ι.motiveCount - 1 - (idx - ι.nparams)
              by_cases hm : mIdx < ι.nsorts
              · have hfl : flattenMotives rms ⟨mIdx, by omega⟩ = rms (.inl ⟨mIdx, hm⟩) := by
                  simp [flattenMotives, hm]
                rw [hfl]
                exact hrms (.inl ⟨mIdx, hm⟩)
              · have hfl : flattenMotives rms ⟨mIdx, by omega⟩ = rms (.inr ⟨mIdx - ι.nsorts, by omega⟩) := by
                  simp [flattenMotives, hm]
                rw [hfl]
                have hidxEq : ι.motiveIdx (.inr ⟨mIdx - ι.nsorts, by omega⟩) = mIdx := by
                  simp [IndSig.motiveIdx]; omega
                simpa [hidxEq] using hrms (.inr ⟨mIdx - ι.nsorts, by omega⟩)
          -- 3. Minors (primary + auxiliary)
          obtain ⟨hs5, hPMinSz, hPMinGet⟩ := mapMStore_eq_some hs4 (fun _ _ _ _ hi hf => by
            obtain ⟨_, sA, hA, hf⟩ := storeM_bind_eq_some hf
            obtain ⟨_, rfl⟩ := storeM_pure_eq_some hf
            exact (StorePres.mapMStore fun _ => ⟨fun _ _ _ hi' hf' => by
              obtain ⟨_, _, hf'⟩ := storeM_ofOption_bind_eq_some hf'
              obtain ⟨_, sB, hB', hf'⟩ := storeM_bind_eq_some hf'
              obtain ⟨_, sC, hC, hf'⟩ := storeM_bind_eq_some hf'
              obtain ⟨sD, hD, hf'⟩ := storeM_guardConv_bind_eq_some hf'
              obtain ⟨_, rfl⟩ := storeM_pure_eq_some hf'
              exact ih.conv_inv (ih.eval_inv (ih.infer_inv hi' hB') hC) hD⟩).pres _ _ _ hi hA) hchkPMin
          obtain ⟨hs6, hAMinSz, hAMinGet⟩ := mapMStore_eq_some hs5 (fun _ _ _ _ hi hf => by
            obtain ⟨_, sA, hA, hf⟩ := storeM_bind_eq_some hf
            obtain ⟨_, rfl⟩ := storeM_pure_eq_some hf
            exact (StorePres.mapMStore fun _ => ⟨fun _ _ _ hi' hf' => by
              obtain ⟨_, _, hf'⟩ := storeM_ofOption_bind_eq_some hf'
              obtain ⟨_, sB, hB', hf'⟩ := storeM_bind_eq_some hf'
              obtain ⟨_, sC, hC, hf'⟩ := storeM_bind_eq_some hf'
              obtain ⟨sD, hD, hf'⟩ := storeM_guardConv_bind_eq_some hf'
              obtain ⟨_, rfl⟩ := storeM_pure_eq_some hf'
              exact ih.conv_inv (ih.eval_inv (ih.infer_inv hi' hB') hC) hD⟩).pres _ _ _ hi hA) hchkAMin
          have hallMins : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)),
              ∃ min' : Expr ζ ℓ₀ k,
                KExpr.Denotes E ℓ₀ k (mins[ι.minorIdx t c]'(hminsSz.symm ▸ ι.minorIdx_lt t c)) min' ∧
                E[Γ] ⊢ (min'.instL fun j => ⟦ls j⟧).subst σ :
                  E.allCaseFnType η (fun j => ⟦(rls j).inst ls⟧)
                    (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                    (fun u => ((ms' u).instL fun j => ⟦ls j⟧).subst σ) t c := by
            intro t c
            cases t with
            | inl s₀ =>
              have hs₀_lt : s₀.val < kI.nsorts := by rw [hden.nsorts_eq]; exact s₀.isLt
              obtain ⟨sRow, _, hsRow, _, hrow⟩ := hPMinGet s₀.val (by simp [hs₀_lt]) (by rw [hPMinSz]; simp [hs₀_lt])
              simp only [Array.getElem_ofFn, Fin.getElem_fin] at hrow
              obtain ⟨_, _, hrowInner, _⟩ := storeM_bind_eq_some hrow
              obtain ⟨_, hcolSz, hcolGet⟩ := mapMStore_eq_some hsRow (fun _ _ _ _ hi' hf' => by
                obtain ⟨_, _, hf'⟩ := storeM_ofOption_bind_eq_some hf'
                obtain ⟨_, sB, hB', hf'⟩ := storeM_bind_eq_some hf'
                obtain ⟨_, sC, hC, hf'⟩ := storeM_bind_eq_some hf'
                obtain ⟨sD, hD, hf'⟩ := storeM_guardConv_bind_eq_some hf'
                obtain ⟨_, rfl⟩ := storeM_pure_eq_some hf'
                exact ih.conv_inv (ih.eval_inv (ih.infer_inv hi' hB') hC) hD) hrowInner
              have hc_lt : c.val < (kI.ctors[s₀.val]'(hden.ctorsSize.symm ▸ s₀.isLt)).size := by
                rw [hden.ctorsRow s₀]; exact c.isLt
              obtain ⟨sA, _, hsA, _, hstep_c⟩ := hcolGet c.val (by simp [hc_lt]) (by rw [hcolSz]; simp [hc_lt])
              have hmi_eq : kI.minorIdx (.inl s₀.val) c.val = ι.minorIdx (.inl s₀) c :=
                hden.minorIdx_eq (.inl s₀) c
              have hmi_lt : kI.minorIdx (.inl s₀.val) c.val < mins.size := by
                rw [hmi_eq, hminsSz]; exact ι.minorIdx_lt (.inl s₀) c
              simp only [Array.getElem_ofFn] at hstep_c
              obtain ⟨minE, hminE, hstep_c⟩ := storeM_ofOption_bind_eq_some hstep_c
              rw [Array.getElem?_eq_getElem hmi_lt, Option.some.injEq] at hminE; subst hminE
              obtain ⟨tmin, sB, htmin, hstep_c⟩ := storeM_bind_eq_some hstep_c
              obtain ⟨exp, sC, hexp, hstep_c⟩ := storeM_bind_eq_some hstep_c
              obtain ⟨sD, hcm, _⟩ := storeM_guardConv_bind_eq_some hstep_c
              have hsB := ih.infer_inv hsA htmin
              have hsC := ih.eval_inv hsB hexp
              obtain ⟨min', Tmin, hminDen, htminRep, hminTy⟩ := ih.infer hsA hΓ hρ' hσ hℓ hlsParam hsurj htmin
              have hminDen' : KExpr.Denotes E ℓ₀ k
                  (mins[ι.minorIdx (.inl s₀) c]'(hminsSz.symm ▸ ι.minorIdx_lt (.inl s₀) c)) min' := by
                simpa [hmi_eq] using hminDen
              obtain ⟨cE', hcEDen, hcEEq⟩ := kPrimaryCaseFnTypeExpr_spec hlu hden s₀ c
                (fun j => ⟦(rls j).inst ls⟧) rps rms
              obtain ⟨rExp, hrExp, hdefExp⟩ := ih.eval hsB hΓ hcEDen hcaseEnv hexp
              have hcEEq' : (cE'.instL fun j => ⟦(rls j).inst ls⟧).subst (Fin.append (flattenMotives rms) rps) =
                  E.allCaseFnType η (fun j => ⟦(rls j).inst ls⟧) rps rms (.inl s₀) c := hcEEq
              rw [hcEEq'] at hdefExp
              have hcCongr := hB.allCaseFnType_congr (.inl s₀) c hΓ hps_arg hmsEq
              have ⟨u, hcSort⟩ := hcCongr.right
              have hExpEq := hdefExp (.sort u) hcSort
              have ⟨_, hTminSort⟩ := hminTy.regular
              have hconvEq := ih.conv hsC hΓ htminRep hrExp hTminSort hExpEq.right hcm
              exact ⟨min', hminDen',
                ((TypeEq.ofDefEq hconvEq).trans ((TypeEq.ofDefEq hExpEq.symm).trans hcCongr.symm)).conv hminTy⟩
            | inr a =>
              have ha_lt : a.val < kI.nnested := by rw [hden.nnested_eq]; exact a.isLt
              obtain ⟨sRow, _, hsRow, _, hrow⟩ := hAMinGet a.val (by simp [ha_lt]) (by rw [hAMinSz]; simp [ha_lt])
              simp only [Array.getElem_ofFn, Fin.getElem_fin] at hrow
              obtain ⟨_, _, hrowInner, _⟩ := storeM_bind_eq_some hrow
              obtain ⟨_, hcolSz, hcolGet⟩ := mapMStore_eq_some hsRow (fun _ _ _ _ hi' hf' => by
                obtain ⟨_, _, hf'⟩ := storeM_ofOption_bind_eq_some hf'
                obtain ⟨_, sB, hB', hf'⟩ := storeM_bind_eq_some hf'
                obtain ⟨_, sC, hC, hf'⟩ := storeM_bind_eq_some hf'
                obtain ⟨sD, hD, hf'⟩ := storeM_guardConv_bind_eq_some hf'
                obtain ⟨_, rfl⟩ := storeM_pure_eq_some hf'
                exact ih.conv_inv (ih.eval_inv (ih.infer_inv hi' hB') hC) hD) hrowInner
              have hc_lt : c.val < (kI.auxSorts[a.val]'(hden.auxSize.symm ▸ a.isLt)).ctors.size := by
                rw [(hden.auxSorts a).ctorsSize]; exact c.isLt
              obtain ⟨sA, _, hsA, _, hstep_c⟩ := hcolGet c.val (by simp [hc_lt]) (by rw [hcolSz]; simp [hc_lt])
              have hmi_eq : kI.minorIdx (.inr a.val) c.val = ι.minorIdx (.inr a) c :=
                hden.minorIdx_eq (.inr a) c
              have hmi_lt : kI.minorIdx (.inr a.val) c.val < mins.size := by
                rw [hmi_eq, hminsSz]; exact ι.minorIdx_lt (.inr a) c
              simp only [Array.getElem_ofFn] at hstep_c
              obtain ⟨minE, hminE, hstep_c⟩ := storeM_ofOption_bind_eq_some hstep_c
              rw [Array.getElem?_eq_getElem hmi_lt, Option.some.injEq] at hminE; subst hminE
              obtain ⟨tmin, sB, htmin, hstep_c⟩ := storeM_bind_eq_some hstep_c
              obtain ⟨exp, sC, hexp, hstep_c⟩ := storeM_bind_eq_some hstep_c
              obtain ⟨sD, hcm, _⟩ := storeM_guardConv_bind_eq_some hstep_c
              have hsB := ih.infer_inv hsA htmin
              have hsC := ih.eval_inv hsB hexp
              obtain ⟨min', Tmin, hminDen, htminRep, hminTy⟩ := ih.infer hsA hΓ hρ' hσ hℓ hlsParam hsurj htmin
              have hminDen' : KExpr.Denotes E ℓ₀ k
                  (mins[ι.minorIdx (.inr a) c]'(hminsSz.symm ▸ ι.minorIdx_lt (.inr a) c)) min' := by
                simpa [hmi_eq] using hminDen
              obtain ⟨cE', hcEDen, hcEEq⟩ := kAuxCaseFnTypeExpr_spec hkE hden a c
                (fun j => ⟦(rls j).inst ls⟧) rps rms
              obtain ⟨rExp, hrExp, hdefExp⟩ := ih.eval hsB hΓ hcEDen hcaseEnv hexp
              have hcEEq' : (cE'.instL fun j => ⟦(rls j).inst ls⟧).subst (Fin.append (flattenMotives rms) rps) =
                  E.allCaseFnType η (fun j => ⟦(rls j).inst ls⟧) rps rms (.inr a) c := hcEEq
              rw [hcEEq'] at hdefExp
              have hcCongr := hB.allCaseFnType_congr (.inr a) c hΓ hps_arg hmsEq
              have ⟨u, hcSort⟩ := hcCongr.right
              have hExpEq := hdefExp (.sort u) hcSort
              have ⟨_, hTminSort⟩ := hminTy.regular
              have hconvEq := ih.conv hsC hΓ htminRep hrExp hTminSort hExpEq.right hcm
              exact ⟨min', hminDen',
                ((TypeEq.ofDefEq hconvEq).trans ((TypeEq.ofDefEq hExpEq.symm).trans hcCongr.symm)).conv hminTy⟩
          choose mins' hdmins hminsTy using hallMins
          -- 4. Target sort `s : ι.SortIdx`, target indices `is'`, `ris`, and `expectedMajTy`
          have htarget_res : StoreInv E ℓ s7 ∧ ∃ (s : ι.SortIdx)
              (hsNatEq : sNat = IndSig.sortIdxToSum s)
              (hisSz : is.size = ι.allNindices s)
              (hvisSz : vis.size = ι.allNindices s)
              (is' : Fin (ι.allNindices s) → Expr ζ ℓ₀ k)
              (ris : Fin (ι.allNindices s) → Expr ζ ℓ n)
              (expMajExpr : Expr ζ ℓ n),
                (∀ i : Fin (ι.allNindices s), KExpr.Denotes E ℓ₀ k (is[i.val]'(hisSz.symm ▸ i.isLt)) (is' i)) ∧
                (∀ i : Fin (ι.allNindices s), Val.Rep E Γ (vis[i.val]'(hvisSz.symm ▸ i.isLt)) (ris i)) ∧
                (∀ i : Fin (ι.allNindices s),
                  E[Γ] ⊢ ((is' i).instL fun j => ⟦ls j⟧).subst σ ≡ ris i :
                    E.allIndexType η (fun j => ⟦(rls j).inst ls⟧) s
                      (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                      (fun j => ((is' j).instL fun j => ⟦ls j⟧).subst σ) i) ∧
                Val.Rep E Γ expectedMajTy expMajExpr ∧
                E[Γ] ⊢ (E.get η).block.sortType η s (fun j => ⟦(rls j).inst ls⟧)
                    (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                    (fun j => ((is' j).instL fun j => ⟦ls j⟧).subst σ) ≡ expMajExpr typ := by
            cases sNat with
            | inl s₀ =>
              obtain ⟨idxTele, hidx, htarget⟩ := storeM_ofOption_bind_eq_some htarget
              have hs : s₀ < ι.nsorts := by
                have : s₀ < kI.indices.size := by
                  by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hidx; cases hidx
                rw [hden.indicesSize] at this; exact this
              rw [Array.getElem?_eq_getElem (by rw [hden.indicesSize]; exact hs), Option.some.injEq] at hidx
              subst hidx
              obtain ⟨vis', sA, hvis_c, htarget⟩ := storeM_bind_eq_some htarget
              obtain ⟨hp, rfl⟩ := storeM_pure_eq_some htarget
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
              obtain ⟨hsA, hisSz, hvisSz, is', ris, hdis, hris, hisEq⟩ :=
                checkTele_sound hE ih hs6 hΓ hρ' hσ hℓ hlsParam hsurj (hB.indices ⟨s₀, hs⟩) hinitPs hrps_wf (hden.indices ⟨s₀, hs⟩) hvis_c
              have his_arg : ∀ i : Fin (ι.nindices ⟨s₀, hs⟩),
                  E[Γ] ⊢ ((is' i).instL fun j => ⟦ls j⟧).subst σ ≡ ris i :
                    (E.get η).block.indexType (fun j => ⟦(rls j).inst ls⟧) ⟨s₀, hs⟩
                      (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                      (fun j => ((is' j).instL fun j => ⟦ls j⟧).subst σ) i := by
                intro i
                have hi := hisEq i
                have ⟨u, hty⟩ := hi.regular
                have hcongr : E[Γ] ⊢
                    ((((E.get η).block.indices ⟨s₀, hs⟩).entry (Nat.le_add_right ι.nparams i.val) (by omega)).instL fun j => ⟦(rls j).inst ls⟧).subst
                      (Fin.append rps fun prev : Fin i.val =>
                        ((is' ⟨prev.val, by omega⟩).instL fun j => ⟦ls j⟧).subst σ) ≡
                    (E.get η).block.indexType (fun j => ⟦(rls j).inst ls⟧) ⟨s₀, hs⟩
                      (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                      (fun j => ((is' j).instL fun j => ⟦ls j⟧).subst σ) i : .sort u := by
                  unfold Inductive.indexType
                  rw [← ctx_entry_eq_proj ((E.get η).block.indices ⟨s₀, hs⟩) i]
                  refine Defeq.subst_congr_or_eq hE hΓ ?_ hty
                  intro v
                  cases v using Fin.addCases with
                  | left p => exact .inr ⟨_, by simpa [Fin.append_left] using (hps_arg p).symm⟩
                  | right q => exact .inl (by simp [Fin.append_right, Fin.castLE])
                exact (TypeEq.ofDefEq hcongr).conv hi
              exact ⟨hsA, .inl ⟨s₀, hs⟩, rfl, hisSz, hvisSz, is', ris,
                .ind η ⟨s₀, hs⟩ (fun j => ⟦(rls j).inst ls⟧) rps ris,
                hdis, hris, his_arg,
                .neutral (sp' := []) (.ind hs hlu (by simp [hflsSz']) hls' hvpsSz hrps hvisSz hris)
                  rfl (fun _ hi => absurd hi (by simp)),
                .ofDefEq (Defeq.indDF hps_arg his_arg)⟩
            | inr a =>
              obtain ⟨kaux, hkaux, htarget⟩ := storeM_ofOption_bind_eq_some htarget
              have ha : a < ι.nnested := by
                have : a < kI.auxSorts.size := by
                  by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hkaux; cases hkaux
                rw [hden.auxSize] at this; exact this
              rw [Array.getElem?_eq_getElem (by rw [hden.auxSize]; exact ha), Option.some.injEq] at hkaux
              subst hkaux
              have hauxden := hden.auxSorts ⟨a, ha⟩
              obtain ⟨kIa, hkIa, hkIa_den⟩ := hkE.getInd_of_lookup hauxden.containerLookup
              simp only [hkIa] at htarget
              have hsA_lt : (kI.auxSorts[a]'(hden.auxSize.symm ▸ ha)).sort < kIa.indices.size := by
                rw [hkIa_den.indicesSize, hauxden.sortEq]; exact ((E.get η).block.auxSorts ⟨a, ha⟩).sort.isLt
              obtain ⟨idxT, hidxT, htarget⟩ := storeM_ofOption_bind_eq_some htarget
              rw [Array.getElem?_eq_getElem hsA_lt, Option.some.injEq] at hidxT; subst hidxT
              obtain ⟨vauxPs, sA, hvauxPs, htarget⟩ := storeM_bind_eq_some htarget
              obtain ⟨vis', sB, hvis_c, htarget⟩ := storeM_bind_eq_some htarget
              obtain ⟨hp, rfl⟩ := storeM_pure_eq_some htarget
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
              choose auxRls hauxRls hauxRlsEq using hauxden.levels
              have hauxLsDen : ∀ j : Fin ((E.get η).block.auxSorts ⟨a, ha⟩).containerSig.nlevels,
                  FLevel.Denotes (((kI.auxSorts[a]'(hden.auxSize.symm ▸ ha)).levels.map
                    (·.inst (fls.map (·.inst flsρ))))[j.val]'(by simp [hauxden.levelsSize]))
                    ((auxRls j).inst fun i => (rls i).inst ls) :=
                envRep_inst_levels hauxden.levelsSize hauxRls (by simp [hflsSz']) hls'
              have hauxLsEq : (fun j => (⟦(auxRls j).inst fun i => (rls i).inst ls⟧ : Level ℓ)) =
                  (E.get η).block.auxLevels ⟨a, ha⟩ (fun i => ⟦(rls i).inst ls⟧) := by
                funext j; dsimp only [Inductive.auxLevels]; rw [← hauxRlsEq j]; exact (level_inst_mk _ (auxRls j)).symm
              obtain ⟨hvauxPsSz, hsA, rauxPs, hrauxPs, hdefAuxPs⟩ :=
                eval_array_sound ih hs6 hΓ hauxden.paramsSize hauxden.params hinitPs hvauxPs
              have hauxPs_arg : ∀ q : Fin ((E.get η).block.auxSorts ⟨a, ha⟩).containerSig.nparams,
                  E[Γ] ⊢ (E.get η).block.auxParams η ⟨a, ha⟩ (fun i => ⟦(rls i).inst ls⟧)
                      (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ) q ≡ rauxPs q :
                    (E.get ((E.get η).block.auxSorts ⟨a, ha⟩).head).block.paramType
                      ((E.get η).block.auxLevels ⟨a, ha⟩ (fun i => ⟦(rls i).inst ls⟧))
                      ((E.get η).block.auxParams η ⟨a, ha⟩ (fun i => ⟦(rls i).inst ls⟧)
                        (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)) q := by
                intro q
                have h1 := hB.auxParams_congr ⟨a, ha⟩ q hps_arg
                exact h1.trans (hdefAuxPs q _ h1.right)
              have hrauxPs_wf : E[Γ] ⊢ rauxPs ⊣
                  (E.get ((E.get η).block.auxSorts ⟨a, ha⟩).head).block.params{fun j => (⟦(auxRls j).inst fun i => (rls i).inst ls⟧ : Level ℓ)} := by
                rw [hauxLsEq]
                exact (Inductive.paramSubstEq (fun q => (hB.auxInductiveWF ⟨a, ha⟩).paramType_conv q hauxPs_arg)).left
              have hinitAuxPs : EnvRep E Γ
                  (VEnv.mk ((kI.auxSorts[a]'(hden.auxSize.symm ▸ ha)).levels.map (·.inst (fls.map (·.inst flsρ))))
                    vauxPs.toList.reverse)
                  (fun j => (auxRls j).inst fun i => (rls i).inst ls) rauxPs := by
                have h0 : EnvRep E Γ
                    (VEnv.mk ((kI.auxSorts[a]'(hden.auxSize.symm ▸ ha)).levels.map (·.inst (fls.map (·.inst flsρ)))) [])
                    (fun j => (auxRls j).inst fun i => (rls i).inst ls) Fin.elim0 :=
                  .mk (by simp [hauxden.levelsSize]) hauxLsDen rfl (fun _ hi => absurd hi (by omega))
                exact envRep_init_params h0 hvauxPsSz hrauxPs
              have hidxDenA : KTele.Denotes E _ _ _
                  (kIa.indices[(kI.auxSorts[a]'(hden.auxSize.symm ▸ ha)).sort]'hsA_lt)
                  ((E.get ((E.get η).block.auxSorts ⟨a, ha⟩).head).block.indices ((E.get η).block.auxSorts ⟨a, ha⟩).sort) := by
                simpa [hauxden.sortEq] using hkIa_den.indices ((E.get η).block.auxSorts ⟨a, ha⟩).sort
              obtain ⟨hsB, hisSz, hvisSz, isA', risA, hdisA, hrisA, hisEqA⟩ :=
                checkTele_sound hE ih hsA hΓ hρ' hσ hℓ hlsParam hsurj
                  ((hB.auxInductiveWF ⟨a, ha⟩).indices ((E.get η).block.auxSorts ⟨a, ha⟩).sort)
                  hinitAuxPs hrauxPs_wf hidxDenA hvis_c
              have hni := ((E.get η).block.auxSorts ⟨a, ha⟩).nindices_eq
              let is' : Fin (ι.auxNindices ⟨a, ha⟩) → Expr ζ ℓ₀ k := fun i => isA' (i.cast hni.symm)
              let ris : Fin (ι.auxNindices ⟨a, ha⟩) → Expr ζ ℓ n := fun i => risA (i.cast hni.symm)
              have his_arg : ∀ i : Fin (ι.auxNindices ⟨a, ha⟩),
                  E[Γ] ⊢ ((is' i).instL fun j => ⟦ls j⟧).subst σ ≡ ris i :
                    E.allIndexType η (fun j => ⟦(rls j).inst ls⟧) (.inr ⟨a, ha⟩)
                      (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                      (fun j => ((is' j).instL fun j => ⟦ls j⟧).subst σ) i := by
                intro i
                have hi := hisEqA (i.cast hni.symm)
                rw [hauxLsEq] at hi
                have ⟨u, hty⟩ := hi.regular
                have hcongr : E[Γ] ⊢
                    ((((E.get ((E.get η).block.auxSorts ⟨a, ha⟩).head).block.indices
                      ((E.get η).block.auxSorts ⟨a, ha⟩).sort).entry
                      (Nat.le_add_right _ i.val) (by omega)).instL
                      ((E.get η).block.auxLevels ⟨a, ha⟩ (fun j => ⟦(rls j).inst ls⟧))).subst
                      (Fin.append rauxPs fun prev : Fin i.val =>
                        ((isA' ⟨prev.val, by omega⟩).instL fun j => ⟦ls j⟧).subst σ) ≡
                    (E.get ((E.get η).block.auxSorts ⟨a, ha⟩).head).block.indexType
                      ((E.get η).block.auxLevels ⟨a, ha⟩ (fun j => ⟦(rls j).inst ls⟧))
                      ((E.get η).block.auxSorts ⟨a, ha⟩).sort
                      ((E.get η).block.auxParams η ⟨a, ha⟩ (fun j => ⟦(rls j).inst ls⟧)
                        (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ))
                      (fun j => ((isA' j).instL fun j => ⟦ls j⟧).subst σ) (i.cast hni.symm) : .sort u := by
                  unfold Inductive.indexType
                  rw [← ctx_entry_eq_proj ((E.get ((E.get η).block.auxSorts ⟨a, ha⟩).head).block.indices
                    ((E.get η).block.auxSorts ⟨a, ha⟩).sort) (i.cast hni.symm)]
                  refine Defeq.subst_congr_or_eq hE hΓ ?_ hty
                  intro v
                  cases v using Fin.addCases with
                  | left q => exact .inr ⟨_, by simpa [Fin.append_left] using (hauxPs_arg q).symm⟩
                  | right r => exact .inl (by simp [Fin.append_right, Fin.castLE])
                have h1 := (TypeEq.ofDefEq hcongr).conv hi
                simpa [Env.allIndexType, is', ris] using h1
              have hsortEq : E[Γ] ⊢
                  (E.get η).block.sortType η (.inr ⟨a, ha⟩) (fun j => ⟦(rls j).inst ls⟧)
                    (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                    (fun j => ((is' j).instL fun j => ⟦ls j⟧).subst σ) ≡
                  .ind ((E.get η).block.auxSorts ⟨a, ha⟩).head ((E.get η).block.auxSorts ⟨a, ha⟩).sort
                    (fun j => ⟦(auxRls j).inst fun i => (rls i).inst ls⟧) rauxPs risA :
                  .sort ((E.get ((E.get η).block.auxSorts ⟨a, ha⟩).head).block.level{
                    (E.get η).block.auxLevels ⟨a, ha⟩ (fun i => ⟦(rls i).inst ls⟧)}) := by
                rw [hauxLsEq]
                simp only [Inductive.sortType_inr]
                refine Defeq.indDF hauxPs_arg fun i => ?_
                have h1 := his_arg (i.cast hni)
                simpa [Env.allIndexType, is', ris] using h1
              refine ⟨hsB, .inr ⟨a, ha⟩, rfl, hisSz.trans hni, hvisSz.trans hni, is', ris,
                .ind ((E.get η).block.auxSorts ⟨a, ha⟩).head ((E.get η).block.auxSorts ⟨a, ha⟩).sort
                  (fun j => ⟦(auxRls j).inst fun i => (rls i).inst ls⟧) rauxPs risA,
                fun i => by simpa [is'] using hdisA (i.cast hni.symm),
                fun i => by simpa [ris] using hrisA (i.cast hni.symm),
                his_arg,
                (by
                  rw [hauxden.sortEq]
                  exact .neutral (sp' := [])
                    (.ind ((E.get η).block.auxSorts ⟨a, ha⟩).sort.isLt
                      hauxden.containerLookup (by simp [hauxden.levelsSize]) hauxLsDen
                      hvauxPsSz hrauxPs hvisSz hrisA)
                    rfl (fun _ hi => absurd hi (by simp))),
                .ofDefEq hsortEq⟩
          obtain ⟨hs7, s, hsNatEq, hisSz, hvisSz, is', ris, expMajExpr, hdis, hris, his_arg, hexpRep, hexpEq⟩ := htarget_res
          -- 5. Major premise + motive application
          have hs8 := ih.infer_inv hs7 htmaj
          have hs9 := ih.conv_inv hs8 hcmaj
          have hs10 := ih.eval_inv hs9 hvmaj
          obtain ⟨maj', Tmaj, hmajDen, htmajRep, hmajTy⟩ := ih.infer hs7 hΓ hρ' hσ hℓ hlsParam hsurj htmaj
          have ⟨_, hTmajSort⟩ := hmajTy.regular
          have ⟨_, hexpSort⟩ := hexpEq.right
          have hmajConv := ih.conv hs8 hΓ htmajRep hexpRep hTmajSort hexpSort hcmaj
          have hmajTy' : E[Γ] ⊢ (maj'.instL fun j => ⟦ls j⟧).subst σ :
              (E.get η).block.sortType η s (fun j => ⟦(rls j).inst ls⟧)
                (fun p => ((ps' p).instL fun j => ⟦ls j⟧).subst σ)
                (fun j => ((is' j).instL fun j => ⟦ls j⟧).subst σ) :=
            ((TypeEq.ofDefEq hmajConv).trans hexpEq.symm).conv hmajTy
          obtain ⟨rmaj, hrmaj, hdefmaj⟩ := ih.eval hs9 hΓ hmajDen hρ' hvmaj
          have hmajEq := hdefmaj _ hmajTy'
          have hmi_eq : kI.motiveIdx sNat = ι.motiveIdx s := by
            rw [hsNatEq]; exact hden.motiveIdx_eq s
          have hmi_lt : kI.motiveIdx sNat < vms.size := by
            rw [hmi_eq, hvmsSz']; exact ι.motiveIdx_lt s
          rw [Array.getElem?_eq_getElem hmi_lt, Option.some.injEq] at hmot
          subst hmot
          have hmotRep : Val.Rep E Γ (vms[kI.motiveIdx sNat]'hmi_lt) (rms s) := by
            simpa [hmi_eq] using hrms s
          obtain ⟨hs11, e1, he1, hdef1⟩ := array_foldlM_apply_sound hE ih hs10 hΓ hmotRep hvisSz hris hr1
          obtain ⟨r, hr, hdefr⟩ := ih.apply hs11 hΓ he1 hrmaj happ
          have hresCongr := hB.motiveResult_congr s hΓ hps_arg (hmsEq s) his_arg hmajEq
          have hresApp1 : E[Γ] ⊢ .app ((rms s).apps ris) rmaj ≡ .app e1 rmaj : .sort ⟦rl.inst ls⟧ :=
            (Frame.app rmaj).plug_defeq hE hΓ (fun h => hdef1 _ h) hresCongr.right
          have hresApp2 := hresApp1.trans (hdefr _ hresApp1.right)
          have hrecTy := Defeq.recrDF hal (fun p => (hps_arg p).left) hmsTy hminsTy
            (fun i => (his_arg i).left) hmajTy' hresCongr.left
          refine ⟨.recr η s (fun j => ⟦rls j⟧) ⟦rl⟧ ps' ms' mins' is' maj', r,
            .recr hlu hsNatEq hflsSz' hdrls hdrl hpsSz hdps hmsSz hdms hminsSz hdmins hisSz hdis hmajDen,
            hr, ?_⟩
          simp only [Expr.instL, Expr.subst, level_inst_mk]
          exact ((TypeEq.ofDefEq hresCongr).trans (.ofDefEq hresApp2)).conv hrecTy
        | _ => exact absurd hinf storeM_fail_ne_some
    | quot pos fl α r =>
      dsimp only at hinf
      cases hq : kE[pos]? with
      | none => rw [hq] at hinf; exact absurd hinf storeM_fail_ne_some
      | some ent =>
        rw [hq] at hinf
        cases ent with
        | quot eqPos =>
          obtain ⟨hv, hinf⟩ := storeM_guard_bind_eq_some hinf
          dsimp only [VEnv.levels] at hv
          rw [hρls] at hv
          obtain ⟨rl, hrl⟩ := checkLevelValid_sound hv
          obtain ⟨η, hlu, _⟩ := hkE.getQuot hq
          obtain ⟨tα, s1, htα, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨s2, hcα, hinf⟩ := storeM_guardConv_bind_eq_some hinf
          obtain ⟨vα, s3, hvα, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨tr, s4, htr, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨relTy, s5, hrel, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨s6, hcr, hinf⟩ := storeM_guardConv_bind_eq_some hinf
          obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
          have hs1 := ih.infer_inv hst htα
          have hs2 := ih.conv_inv hs1 hcα
          have hs3 := ih.eval_inv hs2 hvα
          have hs4 := ih.infer_inv hs3 htr
          have hs5 := ih.eval_inv hs4 hrel
          have hl' := hrl.inst hρls hdρls
          obtain ⟨α', Tα, hαDen, htαRep, hαTy⟩ := ih.infer hst hΓ hρ' hσ hℓ hlsParam hsurj htα
          have ⟨_, hTαSort⟩ := hαTy.regular
          have hαConv := ih.conv hs1 hΓ htαRep (.sort hl') hTαSort Defeq.sortDF hcα
          have hαSort : E[Γ] ⊢ (α'.instL fun j => ⟦ls j⟧).subst σ : .sort ⟦rl.inst ls⟧ :=
            (TypeEq.ofDefEq hαConv).conv hαTy
          obtain ⟨rα, hrα, hdefα⟩ := ih.eval hs2 hΓ hαDen hρ' hvα
          have hαEq := hdefα _ hαSort
          obtain ⟨r', Tr, hrDen, htrRep, hrTy⟩ := ih.infer hs3 hΓ hρ' hσ hℓ hlsParam hsurj htr
          have hrelEnv : EnvRep E Γ (VEnv.mk #[fl.inst flsρ] [vα]) (fun _ => rl.inst ls) (fun _ => rα) :=
            .mk rfl (fun j => by cases j with | mk j hj => match j, hj with | 0, _ => exact hl')
              rfl (fun idx hidx => by match idx, hidx with | 0, _ => exact hrα)
          obtain ⟨rRel, hrRel, hdefRel⟩ := ih.eval hs4 hΓ kQuotRelTypeExpr_denotes hrelEnv hrel
          have hrelCongr : E[Γ] ⊢ Quot.relType ((α'.instL fun j => ⟦ls j⟧).subst σ) ≡ Quot.relType rα :
              .sort (Level.imax ⟦rl.inst ls⟧ (Level.imax ⟦rl.inst ls⟧ .one)) :=
            .forallEDF hαEq (.forallEDF (hαEq.wk _) .sortDF (.snocConv (hαEq.wk _) .sortDF))
              (.snocConv hαEq (.forallEDF (hαEq.wk _) .sortDF (.snocConv (hαEq.wk _) .sortDF)))
          have hrelSub : ((Quot.relType (ℓ := 1) (.var ⟨0, Nat.zero_lt_one⟩)).instL fun j => ⟦(fun _ => rl.inst ls) j⟧).subst (fun _ => rα) =
              Quot.relType rα := by
            simp [Quot.relType, Expr.instL, Expr.subst]
            exact ⟨Subst.lift_castSucc (fun _ => rα) ⟨0, Nat.zero_lt_one⟩, rfl⟩
          have hRelEq := hdefRel _ (hrelSub.symm ▸ hrelCongr.right)
          have ⟨_, hTrSort⟩ := hrTy.regular
          have hrConv := ih.conv hs5 hΓ htrRep hrRel hTrSort hRelEq.right hcr
          have hrTy' : E[Γ] ⊢ (r'.instL fun j => ⟦ls j⟧).subst σ : Quot.relType ((α'.instL fun j => ⟦ls j⟧).subst σ) :=
            ((TypeEq.ofDefEq hrConv).trans ((TypeEq.ofDefEq hRelEq.symm).trans (.ofDefEq (hrelSub ▸ hrelCongr.symm)))).conv hrTy
          refine ⟨.quot η ⟦rl⟧ α' r', .sort ⟦rl.inst ls⟧, .quot hlu hrl hαDen hrDen, .sort hl', ?_⟩
          simp only [Expr.instL, Expr.subst, level_inst_mk]
          exact Defeq.quotDF hαSort hrTy'
        | _ => exact absurd hinf storeM_fail_ne_some
    | quotMk pos fl α r a =>
      dsimp only at hinf
      cases hq : kE[pos]? with
      | none => rw [hq] at hinf; exact absurd hinf storeM_fail_ne_some
      | some ent =>
        rw [hq] at hinf
        cases ent with
        | quot eqPos =>
          obtain ⟨hv, hinf⟩ := storeM_guard_bind_eq_some hinf
          dsimp only [VEnv.levels] at hv
          rw [hρls] at hv
          obtain ⟨rl, hrl⟩ := checkLevelValid_sound hv
          obtain ⟨η, hlu, _⟩ := hkE.getQuot hq
          obtain ⟨tα, s1, htα, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨s2, hcα, hinf⟩ := storeM_guardConv_bind_eq_some hinf
          obtain ⟨vα, s3, hvα, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨tr, s4, htr, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨relTy, s5, hrel, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨s6, hcr, hinf⟩ := storeM_guardConv_bind_eq_some hinf
          obtain ⟨vr, s7, hvr, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨ta, s8, hta, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨s9, hca, hinf⟩ := storeM_guardConv_bind_eq_some hinf
          obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
          have hs1 := ih.infer_inv hst htα
          have hs2 := ih.conv_inv hs1 hcα
          have hs3 := ih.eval_inv hs2 hvα
          have hs4 := ih.infer_inv hs3 htr
          have hs5 := ih.eval_inv hs4 hrel
          have hs6 := ih.conv_inv hs5 hcr
          have hs7 := ih.eval_inv hs6 hvr
          have hs8 := ih.infer_inv hs7 hta
          have hl' := hrl.inst hρls hdρls
          obtain ⟨α', Tα, hαDen, htαRep, hαTy⟩ := ih.infer hst hΓ hρ' hσ hℓ hlsParam hsurj htα
          have ⟨_, hTαSort⟩ := hαTy.regular
          have hαSort : E[Γ] ⊢ (α'.instL fun j => ⟦ls j⟧).subst σ : .sort ⟦rl.inst ls⟧ :=
            (TypeEq.ofDefEq (ih.conv hs1 hΓ htαRep (.sort hl') hTαSort Defeq.sortDF hcα)).conv hαTy
          obtain ⟨rα, hrα, hdefα⟩ := ih.eval hs2 hΓ hαDen hρ' hvα
          have hαEq := hdefα _ hαSort
          obtain ⟨r', Tr, hrDen, htrRep, hrTy⟩ := ih.infer hs3 hΓ hρ' hσ hℓ hlsParam hsurj htr
          have hrelEnv : EnvRep E Γ (VEnv.mk #[fl.inst flsρ] [vα]) (fun _ => rl.inst ls) (fun _ => rα) :=
            .mk rfl (fun j => by cases j with | mk j hj => match j, hj with | 0, _ => exact hl')
              rfl (fun idx hidx => by match idx, hidx with | 0, _ => exact hrα)
          obtain ⟨rRel, hrRel, hdefRel⟩ := ih.eval hs4 hΓ kQuotRelTypeExpr_denotes hrelEnv hrel
          have hrelCongr : E[Γ] ⊢ Quot.relType ((α'.instL fun j => ⟦ls j⟧).subst σ) ≡ Quot.relType rα :
              .sort (Level.imax ⟦rl.inst ls⟧ (Level.imax ⟦rl.inst ls⟧ .one)) :=
            .forallEDF hαEq (.forallEDF (hαEq.wk _) .sortDF (.snocConv (hαEq.wk _) .sortDF))
              (.snocConv hαEq (.forallEDF (hαEq.wk _) .sortDF (.snocConv (hαEq.wk _) .sortDF)))
          have hrelSub : ((Quot.relType (ℓ := 1) (.var ⟨0, Nat.zero_lt_one⟩)).instL fun j => ⟦(fun _ => rl.inst ls) j⟧).subst (fun _ => rα) =
              Quot.relType rα := by
            simp [Quot.relType, Expr.instL, Expr.subst]
            exact ⟨Subst.lift_castSucc (fun _ => rα) ⟨0, Nat.zero_lt_one⟩, rfl⟩
          have hRelEq := hdefRel _ (hrelSub.symm ▸ hrelCongr.right)
          have ⟨_, hTrSort⟩ := hrTy.regular
          have hrTy' : E[Γ] ⊢ (r'.instL fun j => ⟦ls j⟧).subst σ : Quot.relType ((α'.instL fun j => ⟦ls j⟧).subst σ) :=
            ((TypeEq.ofDefEq (ih.conv hs5 hΓ htrRep hrRel hTrSort hRelEq.right hcr)).trans
              ((TypeEq.ofDefEq hRelEq.symm).trans (.ofDefEq (hrelSub ▸ hrelCongr.symm)))).conv hrTy
          obtain ⟨rr, hrr, hdefr⟩ := ih.eval hs6 hΓ hrDen hρ' hvr
          have hrEq := hdefr _ hrTy'
          obtain ⟨a', Ta, haDen, htaRep, haTy⟩ := ih.infer hs7 hΓ hρ' hσ hℓ hlsParam hsurj hta
          have ⟨_, hTaSort⟩ := haTy.regular
          have haTy' : E[Γ] ⊢ (a'.instL fun j => ⟦ls j⟧).subst σ : (α'.instL fun j => ⟦ls j⟧).subst σ :=
            ((TypeEq.ofDefEq (ih.conv hs8 hΓ htaRep hrα hTaSort hαEq.right hca)).trans (.ofDefEq hαEq.symm)).conv haTy
          have hqEq := Defeq.quotDF (η := η) hαEq hrEq
          refine ⟨.quotMk η ⟦rl⟧ α' r' a', .quot η ⟦rl.inst ls⟧ rα rr,
            .quotMk hlu hrl hαDen hrDen haDen,
            .neutral (sp' := []) (.quot hlu hl' hrα hrr) rfl (fun _ hi => absurd hi (by simp)), ?_⟩
          simp only [Expr.instL, Expr.subst, level_inst_mk]
          exact (TypeEq.ofDefEq hqEq).conv (Defeq.quotMkDF hαSort hrTy' haTy')
        | _ => exact absurd hinf storeM_fail_ne_some
    | quotLift pos fl₁ fl₂ α r β f h a =>
      dsimp only at hinf
      cases hq : kE[pos]? with
      | none => rw [hq] at hinf; exact absurd hinf storeM_fail_ne_some
      | some ent =>
        rw [hq] at hinf
        cases ent with
        | quot eqPos =>
          obtain ⟨hv, hinf⟩ := storeM_guard_bind_eq_some hinf
          dsimp only [VEnv.levels] at hv
          simp only [Bool.and_eq_true] at hv
          rw [hρls] at hv
          obtain ⟨rl₁, hrl₁⟩ := checkLevelValid_sound hv.1
          obtain ⟨rl₂, hrl₂⟩ := checkLevelValid_sound hv.2
          obtain ⟨η, hlu, heqLu⟩ := hkE.getQuot hq
          obtain ⟨tα, s1, htα, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨s2, hcα, hinf⟩ := storeM_guardConv_bind_eq_some hinf
          obtain ⟨vα, s3, hvα, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨tr, s4, htr, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨relTy, s5, hrel, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨s6, hcr, hinf⟩ := storeM_guardConv_bind_eq_some hinf
          obtain ⟨vr, s7, hvr, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨tβ, s8, htβ, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨s9, hcβ, hinf⟩ := storeM_guardConv_bind_eq_some hinf
          obtain ⟨vβ, s10, hvβ, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨tf, s11, htf, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨arrTy, s12, harr, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨s13, hcf, hinf⟩ := storeM_guardConv_bind_eq_some hinf
          obtain ⟨vf, s14, hvf, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨th, s15, hth, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨compatTy, s16, hcompat, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨s17, hch, hinf⟩ := storeM_guardConv_bind_eq_some hinf
          obtain ⟨ta, s18, hta, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨s19, hca, hinf⟩ := storeM_guardConv_bind_eq_some hinf
          obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
          have hs1 := ih.infer_inv hst htα
          have hs2 := ih.conv_inv hs1 hcα
          have hs3 := ih.eval_inv hs2 hvα
          have hs4 := ih.infer_inv hs3 htr
          have hs5 := ih.eval_inv hs4 hrel
          have hs6 := ih.conv_inv hs5 hcr
          have hs7 := ih.eval_inv hs6 hvr
          have hs8 := ih.infer_inv hs7 htβ
          have hs9 := ih.conv_inv hs8 hcβ
          have hs10 := ih.eval_inv hs9 hvβ
          have hs11 := ih.infer_inv hs10 htf
          have hs12 := ih.eval_inv hs11 harr
          have hs13 := ih.conv_inv hs12 hcf
          have hs14 := ih.eval_inv hs13 hvf
          have hs15 := ih.infer_inv hs14 hth
          have hs16 := ih.eval_inv hs15 hcompat
          have hs17 := ih.conv_inv hs16 hch
          have hs18 := ih.infer_inv hs17 hta
          have hl₁' := hrl₁.inst hρls hdρls
          have hl₂' := hrl₂.inst hρls hdρls
          -- α
          obtain ⟨α', Tα, hαDen, htαRep, hαTy⟩ := ih.infer hst hΓ hρ' hσ hℓ hlsParam hsurj htα
          have hαSort : E[Γ] ⊢ (α'.instL fun j => ⟦ls j⟧).subst σ : .sort ⟦rl₁.inst ls⟧ :=
            (TypeEq.ofDefEq (ih.conv hs1 hΓ htαRep (.sort hl₁') hαTy.regular.choose_spec Defeq.sortDF hcα)).conv hαTy
          obtain ⟨rα, hrα, hdefα⟩ := ih.eval hs2 hΓ hαDen hρ' hvα
          have hαEq := hdefα _ hαSort
          -- r
          obtain ⟨r', Tr, hrDen, htrRep, hrTy⟩ := ih.infer hs3 hΓ hρ' hσ hℓ hlsParam hsurj htr
          have hrelEnv : EnvRep E Γ (VEnv.mk #[fl₁.inst flsρ] [vα]) (fun _ => rl₁.inst ls) (fun _ => rα) :=
            .mk rfl (fun j => by cases j with | mk j hj => match j, hj with | 0, _ => exact hl₁')
              rfl (fun idx hidx => by match idx, hidx with | 0, _ => exact hrα)
          obtain ⟨rRel, hrRel, hdefRel⟩ := ih.eval hs4 hΓ kQuotRelTypeExpr_denotes hrelEnv hrel
          have hrelCongr : E[Γ] ⊢ Quot.relType ((α'.instL fun j => ⟦ls j⟧).subst σ) ≡ Quot.relType rα :
              .sort (Level.imax ⟦rl₁.inst ls⟧ (Level.imax ⟦rl₁.inst ls⟧ .one)) :=
            .forallEDF hαEq (.forallEDF (hαEq.wk _) .sortDF (.snocConv (hαEq.wk _) .sortDF))
              (.snocConv hαEq (.forallEDF (hαEq.wk _) .sortDF (.snocConv (hαEq.wk _) .sortDF)))
          have hrelSub : ((Quot.relType (ℓ := 1) (.var ⟨0, Nat.zero_lt_one⟩)).instL fun j => ⟦(fun _ => rl₁.inst ls) j⟧).subst (fun _ => rα) =
              Quot.relType rα := by
            simp [Quot.relType, Expr.instL, Expr.subst]
            exact ⟨Subst.lift_castSucc (fun _ => rα) ⟨0, Nat.zero_lt_one⟩, rfl⟩
          have hRelEq := hdefRel _ (hrelSub.symm ▸ hrelCongr.right)
          have hrTy' : E[Γ] ⊢ (r'.instL fun j => ⟦ls j⟧).subst σ : Quot.relType ((α'.instL fun j => ⟦ls j⟧).subst σ) :=
            ((TypeEq.ofDefEq (ih.conv hs5 hΓ htrRep hrRel hrTy.regular.choose_spec hRelEq.right hcr)).trans
              ((TypeEq.ofDefEq hRelEq.symm).trans (.ofDefEq (hrelSub ▸ hrelCongr.symm)))).conv hrTy
          obtain ⟨rr, hrr, hdefr⟩ := ih.eval hs6 hΓ hrDen hρ' hvr
          have hrEq := hdefr _ hrTy'
          -- β
          obtain ⟨β', Tβ, hβDen, htβRep, hβTy⟩ := ih.infer hs7 hΓ hρ' hσ hℓ hlsParam hsurj htβ
          have hβSort : E[Γ] ⊢ (β'.instL fun j => ⟦ls j⟧).subst σ : .sort ⟦rl₂.inst ls⟧ :=
            (TypeEq.ofDefEq (ih.conv hs8 hΓ htβRep (.sort hl₂') hβTy.regular.choose_spec Defeq.sortDF hcβ)).conv hβTy
          obtain ⟨rβ, hrβ, hdefβ⟩ := ih.eval hs9 hΓ hβDen hρ' hvβ
          have hβEq := hdefβ _ hβSort
          -- f
          obtain ⟨f', Tf, hfDen, htfRep, hfTy⟩ := ih.infer hs10 hΓ hρ' hσ hℓ hlsParam hsurj htf
          have harrEnv : EnvRep E Γ (VEnv.mk #[] [vt, vα]) Fin.elim0 ![rα, rβ] :=
            .mk rfl (fun j => j.elim0) rfl (fun idx hidx => by
              match idx, hidx with | 0, _ => exact hrβ | 1, _ => exact hrα)
          obtain ⟨rArr, hrArr, hdefArr⟩ := ih.eval hs11 hΓ kArrowExpr_denotes harrEnv harr
          have harrCongr : E[Γ] ⊢ .forallE ((α'.instL fun j => ⟦ls j⟧).subst σ) (((β'.instL fun j => ⟦ls j⟧).subst σ).wk) ≡
              .forallE rα rβ.wk : .sort (Level.imax ⟦rl₁.inst ls⟧ ⟦rl₂.inst ls⟧) :=
            .forallEDF hαEq (hβEq.wk _) (.snocConv hαEq (hβEq.wk _))
          have harrSub : ((.forallE (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) : Expr ζ 0 2).instL fun j => ⟦Fin.elim0 j⟧).subst ![rα, rβ] =
              .forallE rα rβ.wk := by
            simp [Expr.instL, Expr.subst]
            exact Subst.lift_castSucc ![rα, rβ] ⟨1, by omega⟩
          have hArrEq := hdefArr _ (harrSub.symm ▸ harrCongr.right)
          have hfTy' : E[Γ] ⊢ (f'.instL fun j => ⟦ls j⟧).subst σ :
              .forallE ((α'.instL fun j => ⟦ls j⟧).subst σ) (((β'.instL fun j => ⟦ls j⟧).subst σ).wk) :=
            ((TypeEq.ofDefEq (ih.conv hs12 hΓ htfRep hrArr hfTy.regular.choose_spec hArrEq.right hcf)).trans
              ((TypeEq.ofDefEq hArrEq.symm).trans (.ofDefEq (harrSub ▸ harrCongr.symm)))).conv hfTy
          obtain ⟨rf, hrf, hdeff⟩ := ih.eval hs13 hΓ hfDen hρ' hvf
          have hfEq := hdeff _ hfTy'
          -- h (compatibility proof)
          obtain ⟨h', Th, hhDen, hthRep, hhTy⟩ := ih.infer hs14 hΓ hρ' hσ hℓ hlsParam hsurj hth
          have hcompatEnv : EnvRep E Γ (VEnv.mk #[fl₁.inst flsρ, fl₂.inst flsρ] [vf, vt, vr, vα])
              ![rl₁.inst ls, rl₂.inst ls] ![rα, rr, rβ, rf] :=
            .mk rfl (fun j => by cases j with | mk j hj => match j, hj with | 0, _ => exact hl₁' | 1, _ => exact hl₂')
              rfl (fun idx hidx => by
                match idx, hidx with
                | 0, _ => exact hrf | 1, _ => exact hrβ | 2, _ => exact hrr | 3, _ => exact hrα)
          obtain ⟨rCompat, hrCompat, hdefCompat⟩ := ih.eval hs15 hΓ (kQuotCompatTypeExpr_denotes heqLu) hcompatEnv hcompat
          have hcompatSub : ∀ (αx rx βx fx : Expr ζ ℓ n),
              ((Quot.compatType (ℓ := 2) (E.get η).eqHead (.param ⟨1, by omega⟩)
                (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩) (.var ⟨3, by omega⟩)).instL
                fun j => ⟦(![rl₁.inst ls, rl₂.inst ls] : Fin 2 → RawLevel ℓ) j⟧).subst ![αx, rx, βx, fx] =
              Quot.compatType (E.get η).eqHead ⟦rl₂.inst ls⟧ αx rx βx fx := by
            intro αx rx βx fx
            simp [Quot.compatType, Quot.eqApp, Expr.appList, Expr.instL, Expr.subst, Subst.lift, Expr.wk]
            refine ⟨?_, ?_, ?_⟩
            · funext a; match a with | ⟨0, _⟩ => rfl
            · funext p; match p with
              | ⟨0, _⟩ => simp [Subst.lift, Expr.wk]
              | ⟨1, _⟩ => simp [Subst.lift, Expr.wk]; omega
            · funext i; match i with | ⟨0, _⟩ => rfl
          obtain ⟨uCompat, hcompatTy⟩ :=
            Quot.compatType_isType (hE.eqBlock η) hαSort hrTy' hβSort hfTy'
          have hcompatCongr : E[Γ] ⊢
              Quot.compatType (E.get η).eqHead ⟦rl₂.inst ls⟧
                ((α'.instL fun j => ⟦ls j⟧).subst σ) ((r'.instL fun j => ⟦ls j⟧).subst σ)
                ((β'.instL fun j => ⟦ls j⟧).subst σ) ((f'.instL fun j => ⟦ls j⟧).subst σ) ≡
              Quot.compatType (E.get η).eqHead ⟦rl₂.inst ls⟧ rα rr rβ rf : .sort uCompat := by
            rw [← hcompatSub, ← hcompatSub]
            refine Defeq.subst_congr_or_eq hE hΓ ?_ (hcompatSub _ _ _ _ ▸ hcompatTy)
            intro v
            match v with
            | ⟨0, _⟩ => exact .inr ⟨_, hαEq⟩
            | ⟨1, _⟩ => exact .inr ⟨_, hrEq⟩
            | ⟨2, _⟩ => exact .inr ⟨_, hβEq⟩
            | ⟨3, _⟩ => exact .inr ⟨_, hfEq⟩
          have hCompatEq := hdefCompat _ ((hcompatSub rα rr rβ rf).symm ▸ hcompatCongr.right)
          have hhTy' : E[Γ] ⊢ (h'.instL fun j => ⟦ls j⟧).subst σ :
              Quot.compatType (E.get η).eqHead ⟦rl₂.inst ls⟧
                ((α'.instL fun j => ⟦ls j⟧).subst σ) ((r'.instL fun j => ⟦ls j⟧).subst σ)
                ((β'.instL fun j => ⟦ls j⟧).subst σ) ((f'.instL fun j => ⟦ls j⟧).subst σ) :=
            ((TypeEq.ofDefEq (ih.conv hs16 hΓ hthRep hrCompat hhTy.regular.choose_spec hCompatEq.right hch)).trans
              ((TypeEq.ofDefEq hCompatEq.symm).trans (.ofDefEq (hcompatSub rα rr rβ rf ▸ hcompatCongr.symm)))).conv hhTy
          -- a
          obtain ⟨a', Ta, haDen, htaRep, haTy⟩ := ih.infer hs17 hΓ hρ' hσ hℓ hlsParam hsurj hta
          have hqEq := Defeq.quotDF (η := η) hαEq hrEq
          have hqRep : Val.Rep E Γ (.neutral (.quot pos (fl₁.inst flsρ) vα vr) []) (.quot η ⟦rl₁.inst ls⟧ rα rr) :=
            .neutral (sp' := []) (.quot hlu hl₁' hrα hrr) rfl (fun _ hi => absurd hi (by simp))
          have haTy' : E[Γ] ⊢ (a'.instL fun j => ⟦ls j⟧).subst σ :
              .quot η ⟦rl₁.inst ls⟧ ((α'.instL fun j => ⟦ls j⟧).subst σ) ((r'.instL fun j => ⟦ls j⟧).subst σ) :=
            ((TypeEq.ofDefEq (ih.conv hs18 hΓ htaRep hqRep haTy.regular.choose_spec hqEq.right hca)).trans
              (.ofDefEq hqEq.symm)).conv haTy
          refine ⟨.quotLift η ⟦rl₁⟧ ⟦rl₂⟧ α' r' β' f' h' a', rβ,
            .quotLift hlu hrl₁ hrl₂ hαDen hrDen hβDen hfDen hhDen haDen, hrβ, ?_⟩
          simp only [Expr.instL, Expr.subst, level_inst_mk]
          exact (TypeEq.ofDefEq hβEq).conv (Defeq.quotLiftDF hαSort hrTy' hβSort hfTy' hhTy' haTy')
        | _ => exact absurd hinf storeM_fail_ne_some
    | quotInd pos fl α r β f a =>
      dsimp only at hinf
      cases hq : kE[pos]? with
      | none => rw [hq] at hinf; exact absurd hinf storeM_fail_ne_some
      | some ent =>
        rw [hq] at hinf
        cases ent with
        | quot eqPos =>
          obtain ⟨hv, hinf⟩ := storeM_guard_bind_eq_some hinf
          dsimp only [VEnv.levels] at hv
          rw [hρls] at hv
          obtain ⟨rl, hrl⟩ := checkLevelValid_sound hv
          obtain ⟨η, hlu, _⟩ := hkE.getQuot hq
          obtain ⟨tα, s1, htα, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨s2, hcα, hinf⟩ := storeM_guardConv_bind_eq_some hinf
          obtain ⟨vα, s3, hvα, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨tr, s4, htr, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨relTy, s5, hrel, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨s6, hcr, hinf⟩ := storeM_guardConv_bind_eq_some hinf
          obtain ⟨vr, s7, hvr, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨tβ, s8, htβ, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨motTy, s9, hmot, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨s10, hcβ, hinf⟩ := storeM_guardConv_bind_eq_some hinf
          obtain ⟨vβ, s11, hvβ, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨tf, s12, htf, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨minTy, s13, hmin, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨s14, hcf, hinf⟩ := storeM_guardConv_bind_eq_some hinf
          obtain ⟨ta, s15, hta, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨s16, hca, hinf⟩ := storeM_guardConv_bind_eq_some hinf
          obtain ⟨va, s17, hva, hinf⟩ := storeM_bind_eq_some hinf
          have hs1 := ih.infer_inv hst htα
          have hs2 := ih.conv_inv hs1 hcα
          have hs3 := ih.eval_inv hs2 hvα
          have hs4 := ih.infer_inv hs3 htr
          have hs5 := ih.eval_inv hs4 hrel
          have hs6 := ih.conv_inv hs5 hcr
          have hs7 := ih.eval_inv hs6 hvr
          have hs8 := ih.infer_inv hs7 htβ
          have hs9 := ih.eval_inv hs8 hmot
          have hs10 := ih.conv_inv hs9 hcβ
          have hs11 := ih.eval_inv hs10 hvβ
          have hs12 := ih.infer_inv hs11 htf
          have hs13 := ih.eval_inv hs12 hmin
          have hs14 := ih.conv_inv hs13 hcf
          have hs15 := ih.infer_inv hs14 hta
          have hs16 := ih.conv_inv hs15 hca
          have hs17 := ih.eval_inv hs16 hva
          have hl' := hrl.inst hρls hdρls
          -- α
          obtain ⟨α', Tα, hαDen, htαRep, hαTy⟩ := ih.infer hst hΓ hρ' hσ hℓ hlsParam hsurj htα
          have hαSort : E[Γ] ⊢ (α'.instL fun j => ⟦ls j⟧).subst σ : .sort ⟦rl.inst ls⟧ :=
            (TypeEq.ofDefEq (ih.conv hs1 hΓ htαRep (.sort hl') hαTy.regular.choose_spec Defeq.sortDF hcα)).conv hαTy
          obtain ⟨rα, hrα, hdefα⟩ := ih.eval hs2 hΓ hαDen hρ' hvα
          have hαEq := hdefα _ hαSort
          -- r
          obtain ⟨r', Tr, hrDen, htrRep, hrTy⟩ := ih.infer hs3 hΓ hρ' hσ hℓ hlsParam hsurj htr
          have hrelEnv : EnvRep E Γ (VEnv.mk #[fl.inst flsρ] [vα]) (fun _ => rl.inst ls) (fun _ => rα) :=
            .mk rfl (fun j => by cases j with | mk j hj => match j, hj with | 0, _ => exact hl')
              rfl (fun idx hidx => by match idx, hidx with | 0, _ => exact hrα)
          obtain ⟨rRel, hrRel, hdefRel⟩ := ih.eval hs4 hΓ kQuotRelTypeExpr_denotes hrelEnv hrel
          have hrelCongr : E[Γ] ⊢ Quot.relType ((α'.instL fun j => ⟦ls j⟧).subst σ) ≡ Quot.relType rα :
              .sort (Level.imax ⟦rl.inst ls⟧ (Level.imax ⟦rl.inst ls⟧ .one)) :=
            .forallEDF hαEq (.forallEDF (hαEq.wk _) .sortDF (.snocConv (hαEq.wk _) .sortDF))
              (.snocConv hαEq (.forallEDF (hαEq.wk _) .sortDF (.snocConv (hαEq.wk _) .sortDF)))
          have hrelSub : ((Quot.relType (ℓ := 1) (.var ⟨0, Nat.zero_lt_one⟩)).instL fun j => ⟦(fun _ => rl.inst ls) j⟧).subst (fun _ => rα) =
              Quot.relType rα := by
            simp [Quot.relType, Expr.instL, Expr.subst]
            exact ⟨Subst.lift_castSucc (fun _ => rα) ⟨0, Nat.zero_lt_one⟩, rfl⟩
          have hRelEq := hdefRel _ (hrelSub.symm ▸ hrelCongr.right)
          have hrTy' : E[Γ] ⊢ (r'.instL fun j => ⟦ls j⟧).subst σ : Quot.relType ((α'.instL fun j => ⟦ls j⟧).subst σ) :=
            ((TypeEq.ofDefEq (ih.conv hs5 hΓ htrRep hrRel hrTy.regular.choose_spec hRelEq.right hcr)).trans
              ((TypeEq.ofDefEq hRelEq.symm).trans (.ofDefEq (hrelSub ▸ hrelCongr.symm)))).conv hrTy
          obtain ⟨rr, hrr, hdefr⟩ := ih.eval hs6 hΓ hrDen hρ' hvr
          have hrEq := hdefr _ hrTy'
          have hqEq := Defeq.quotDF (η := η) hαEq hrEq
          -- β
          obtain ⟨β', Tβ, hβDen, htβRep, hβTy⟩ := ih.infer hs7 hΓ hρ' hσ hℓ hlsParam hsurj htβ
          have hmotEnv : EnvRep E Γ (VEnv.mk #[fl.inst flsρ] [vr, vα]) (fun _ => rl.inst ls) ![rα, rr] :=
            .mk rfl (fun j => by cases j with | mk j hj => match j, hj with | 0, _ => exact hl')
              rfl (fun idx hidx => by match idx, hidx with | 0, _ => exact hrr | 1, _ => exact hrα)
          obtain ⟨rMot, hrMot, hdefMot⟩ := ih.eval hs8 hΓ (kQuotMotiveTypeExpr_denotes hlu) hmotEnv hmot
          have hmotCongr : E[Γ] ⊢ Quot.motiveType η ⟦rl.inst ls⟧ ((α'.instL fun j => ⟦ls j⟧).subst σ) ((r'.instL fun j => ⟦ls j⟧).subst σ) ≡
              Quot.motiveType η ⟦rl.inst ls⟧ rα rr : .sort (Level.imax ⟦rl.inst ls⟧ .one) :=
            .forallEDF hqEq .sortDF (.snocConv hqEq .sortDF)
          have hmotSub : ((Quot.motiveType (ℓ := 1) η (.param ⟨0, by omega⟩) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)).instL
              fun j => ⟦(fun _ => rl.inst ls) j⟧).subst ![rα, rr] =
              Quot.motiveType η ⟦rl.inst ls⟧ rα rr := by
            simp [Quot.motiveType, Expr.instL, Expr.subst]
            exact ⟨rfl, rfl⟩
          have hMotEq := hdefMot _ (hmotSub.symm ▸ hmotCongr.right)
          have hβTy' : E[Γ] ⊢ (β'.instL fun j => ⟦ls j⟧).subst σ :
              Quot.motiveType η ⟦rl.inst ls⟧ ((α'.instL fun j => ⟦ls j⟧).subst σ) ((r'.instL fun j => ⟦ls j⟧).subst σ) :=
            ((TypeEq.ofDefEq (ih.conv hs9 hΓ htβRep hrMot hβTy.regular.choose_spec hMotEq.right hcβ)).trans
              ((TypeEq.ofDefEq hMotEq.symm).trans (.ofDefEq (hmotSub ▸ hmotCongr.symm)))).conv hβTy
          obtain ⟨rβ, hrβ, hdefβ⟩ := ih.eval hs10 hΓ hβDen hρ' hvβ
          have hβEq := hdefβ _ hβTy'
          -- f
          obtain ⟨f', Tf, hfDen, htfRep, hfTy⟩ := ih.infer hs11 hΓ hρ' hσ hℓ hlsParam hsurj htf
          have hminEnv : EnvRep E Γ (VEnv.mk #[fl.inst flsρ] [vβ, vr, vα]) (fun _ => rl.inst ls) ![rα, rr, rβ] :=
            .mk rfl (fun j => by cases j with | mk j hj => match j, hj with | 0, _ => exact hl')
              rfl (fun idx hidx => by match idx, hidx with | 0, _ => exact hrβ | 1, _ => exact hrr | 2, _ => exact hrα)
          obtain ⟨rMin, hrMin, hdefMin⟩ := ih.eval hs12 hΓ (kQuotMinorTypeExpr_denotes hlu) hminEnv hmin
          have hminSub : ∀ (αx rx βx : Expr ζ ℓ n),
              ((Quot.minorType (ℓ := 1) η (.param ⟨0, by omega⟩) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)).instL
                fun j => ⟦(fun _ => rl.inst ls) j⟧).subst ![αx, rx, βx] =
              Quot.minorType η ⟦rl.inst ls⟧ αx rx βx := by
            intro αx rx βx
            simp [Quot.minorType, Expr.instL, Expr.subst, Subst.lift, Expr.wk]
            rfl
          obtain ⟨uMin, hminTy⟩ := Quot.minorType_isType hαSort hrTy' hβTy'
          have hminCongr : E[Γ] ⊢
              Quot.minorType η ⟦rl.inst ls⟧ ((α'.instL fun j => ⟦ls j⟧).subst σ) ((r'.instL fun j => ⟦ls j⟧).subst σ) ((β'.instL fun j => ⟦ls j⟧).subst σ) ≡
              Quot.minorType η ⟦rl.inst ls⟧ rα rr rβ : .sort uMin := by
            rw [← hminSub, ← hminSub]
            refine Defeq.subst_congr_or_eq hE hΓ ?_ (hminSub _ _ _ ▸ hminTy)
            intro v; match v with
            | ⟨0, _⟩ => exact .inr ⟨_, hαEq⟩
            | ⟨1, _⟩ => exact .inr ⟨_, hrEq⟩
            | ⟨2, _⟩ => exact .inr ⟨_, hβEq⟩
          have hMinEq := hdefMin _ ((hminSub rα rr rβ).symm ▸ hminCongr.right)
          have hfTy' : E[Γ] ⊢ (f'.instL fun j => ⟦ls j⟧).subst σ :
              Quot.minorType η ⟦rl.inst ls⟧ ((α'.instL fun j => ⟦ls j⟧).subst σ) ((r'.instL fun j => ⟦ls j⟧).subst σ) ((β'.instL fun j => ⟦ls j⟧).subst σ) :=
            ((TypeEq.ofDefEq (ih.conv hs13 hΓ htfRep hrMin hfTy.regular.choose_spec hMinEq.right hcf)).trans
              ((TypeEq.ofDefEq hMinEq.symm).trans (.ofDefEq (hminSub rα rr rβ ▸ hminCongr.symm)))).conv hfTy
          -- a + apply
          obtain ⟨a', Ta, haDen, htaRep, haTy⟩ := ih.infer hs14 hΓ hρ' hσ hℓ hlsParam hsurj hta
          have hqRep : Val.Rep E Γ (.neutral (.quot pos (fl.inst flsρ) vα vr) []) (.quot η ⟦rl.inst ls⟧ rα rr) :=
            .neutral (sp' := []) (.quot hlu hl' hrα hrr) rfl (fun _ hi => absurd hi (by simp))
          have haTy' : E[Γ] ⊢ (a'.instL fun j => ⟦ls j⟧).subst σ :
              .quot η ⟦rl.inst ls⟧ ((α'.instL fun j => ⟦ls j⟧).subst σ) ((r'.instL fun j => ⟦ls j⟧).subst σ) :=
            ((TypeEq.ofDefEq (ih.conv hs15 hΓ htaRep hqRep haTy.regular.choose_spec hqEq.right hca)).trans
              (.ofDefEq hqEq.symm)).conv haTy
          obtain ⟨ra, hra, hdefa⟩ := ih.eval hs16 hΓ haDen hρ' hva
          have haEq := hdefa _ haTy'
          obtain ⟨rRes, hrRes, hdefRes⟩ := ih.apply hs17 hΓ hrβ hra hinf
          have hresCongr : E[Γ] ⊢ .app ((β'.instL fun j => ⟦ls j⟧).subst σ) ((a'.instL fun j => ⟦ls j⟧).subst σ) ≡
              .app rβ ra : .prop :=
            Defeq.appDF hqEq.left .sortDF hβEq haEq .sortDF
          have hResEq := hresCongr.trans (hdefRes _ hresCongr.right)
          refine ⟨.quotInd η ⟦rl⟧ α' r' β' f' a', rRes,
            .quotInd hlu hrl hαDen hrDen hβDen hfDen haDen, hrRes, ?_⟩
          simp only [Expr.instL, Expr.subst, level_inst_mk]
          exact (TypeEq.ofDefEq hResEq).conv (Defeq.quotIndDF hαSort hrTy' hβTy' hfTy' haTy' hresCongr.left)
        | _ => exact absurd hinf storeM_fail_ne_some
    | natLit np num =>
      obtain ⟨hnp, hinf⟩ := storeM_guard_bind_eq_some hinf
      simp only [beq_iff_eq] at hnp
      obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
      obtain ⟨ηNat, hluNat⟩ := hka.nat np hnp
      have hrep : Val.Rep E Γ (.neutral (.ind np 0 #[] #[] #[]) []) (Expr.nat ηNat) := by
        have hlv : (fun j : Fin 0 => (⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧ : Level ℓ)) = ![] :=
          funext fun j => j.elim0
        have h0 : (fun p : Fin 0 => (p.elim0 : Expr ζ ℓ n)) = ![] := funext fun p => p.elim0
        have hv : Val.Rep E Γ (.neutral (.ind np 0 #[] #[] #[]) [])
            (.ind ηNat ⟨0, by decide⟩ (fun j => ⟦(Fin.elim0 : Fin 0 → RawLevel ℓ) j⟧)
              (fun p => p.elim0) (fun i => i.elim0)) :=
          Val.Rep.neutral (vsp := []) (sp' := [])
            (.ind (s := 0) (fls := #[]) (vps := #[]) (vis := #[]) (rls := Fin.elim0)
              (by decide) hluNat rfl (fun j => j.elim0) rfl (fun p => p.elim0) rfl (fun i => i.elim0))
            rfl (fun _ hi => absurd hi (by simp))
        simpa [Expr.nat, hlv, h0] using hv
      refine ⟨Expr.natLit ηNat num, Expr.nat ηNat, .natLit hluNat, hrep, ?_⟩
      rw [show Expr.instL (fun j => (⟦ls j⟧ : Level ℓ)) (Expr.natLit ηNat num) = Expr.natLit ηNat num from
        Expr.natLit_instL _ ηNat num, Expr.natLit_subst]
      exact Expr.natLit_typed (E := E) (Γ := Γ) ηNat num
    | strLit spStr str =>
      cases hsp : ka.strPos? with
      | none => rw [hsp] at hinf; exact absurd hinf storeM_fail_ne_some
      | some sa =>
        rw [hsp] at hinf; dsimp only at hinf
        obtain ⟨hposEq, hinf⟩ := storeM_guard_bind_eq_some hinf
        simp only [beq_iff_eq] at hposEq
        obtain ⟨ηNat, ηList, ηChar, ηOfNat, ηOfList, strTy, strLv,
            hN, hL, hC, hON, hOL, hStrTyDen, hstrTy', htyStr⟩ :=
          strLit_typed_of_valid (Γ := Γ) (hka.str sa hsp) str
        rw [hposEq] at hN hL hC hON hOL
        obtain ⟨rT, hrT, hdefT⟩ := ih.eval hst hΓ hStrTyDen (EnvRep.of_nil (rls := Fin.elim0) rfl (fun j => j.elim0)) hinf
        refine ⟨Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str, rT,
          .strLit hN hL hC hON hOL, hrT, ?_⟩
        rw [strLit_instL_subst_eq]
        exact (TypeEq.ofDefEq (hdefT _ hstrTy')).conv htyStr
    | proj pu p s fi fe =>
      obtain ⟨hpuPos, hinf⟩ := storeM_guard_bind_eq_some hinf
      simp only [beq_iff_eq] at hpuPos
      obtain ⟨ηU, hluU, _⟩ := hka.punit pu hpuPos
      obtain ⟨tmaj, s1, htmaj, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨wtmaj, s2, hwtmaj, hinf⟩ := storeM_bind_eq_some hinf
      have hs1 := ih.infer_inv hst htmaj
      have hs2 := ih.whnf_inv hs1 hwtmaj
      obtain ⟨e', Tm, heDen, hTmRep, heTy⟩ := ih.infer hst hΓ hρ' hσ hℓ hlsParam hsurj htmaj
      obtain ⟨rTm, hrTm, hdefTm⟩ := ih.whnf hs1 hΓ hTmRep ⟨_, heTy.regular.choose_spec⟩ hwtmaj
      cases wtmaj with
      | neutral vhM spM =>
        cases vhM with
        | ind p' s' flsM vpsM visM =>
          cases spM with
          | cons _ _ => exact absurd hinf storeM_fail_ne_some
          | nil =>
            dsimp only at hinf
            obtain ⟨hcond, hinf'⟩ := storeM_guard_bind_eq_some hinf
            simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff_size_eq_zero] at hcond
            obtain ⟨⟨hpEq, hsEq⟩, hvis0⟩ := hcond
            subst p'; subst s'
            cases hkI : kE[p]? with
            | none => rw [hkI] at hinf'; exact absurd hinf' storeM_fail_ne_some
            | some ent =>
              rw [hkI] at hinf'
              cases ent with
              | «inductive» kI =>
                dsimp only at hinf'
                obtain ⟨ι, η, hlu, hden⟩ := hkE.getInd hkI
                cases hrTm with | @neutral _ _ _ spI hhdI hlenI _ =>
                cases spI with | cons _ _ => simp at hlenI | nil =>
                cases hhdI with | @ind _ _ _ _ _ _ _ rlsI psI hsI isI hluI hlsI hdlsI hpsI hdpsI hisI _ =>
                cases Option.some.inj (hlu.symm.trans hluI)
                have hs_lt : s < kI.ctors.size := by rw [hden.ctorsSize]; exact hsI
                rw [Array.getElem?_eq_getElem hs_lt] at hinf'; dsimp only at hinf'
                obtain ⟨hcs1, hinf'⟩ := storeM_guard_bind_eq_some hinf'
                simp only [beq_iff_eq] at hcs1
                have hsIdx_lt : s < kI.indices.size := by rw [hden.indicesSize]; exact hsI
                rw [Array.getElem?_eq_getElem hsIdx_lt] at hinf'; dsimp only at hinf'
                obtain ⟨hidx0, hinf'⟩ := storeM_guard_bind_eq_some hinf'
                simp only [Array.isEmpty_iff_size_eq_zero] at hidx0
                have hni0 : ι.nindices ⟨s, hsI⟩ = 0 := by have := (hden.indices ⟨s, hsI⟩).size; omega
                have hi : IsEmpty (Fin (ι.nindices ⟨s, hsI⟩)) := ⟨fun i => absurd i.isLt (by omega)⟩
                have hc0_lt : 0 < ι.nctors ⟨s, hsI⟩ := by rw [← hden.ctorsRow ⟨s, hsI⟩, hcs1]; omega
                let c0 : Fin (ι.nctors ⟨s, hsI⟩) := ⟨0, hc0_lt⟩
                have hcUnique : ∀ d : Fin (ι.nctors ⟨s, hsI⟩), d = c0 := fun d => by
                  have : ι.nctors ⟨s, hsI⟩ = 1 := by rw [← hden.ctorsRow ⟨s, hsI⟩, hcs1]
                  exact Fin.ext (by have := d.isLt; omega)
                have hkcEq : (kI.ctors[s]'hs_lt)[0]! =
                    (kI.ctors[s]'hs_lt)[c0.val]'((hden.ctorsRow ⟨s, hsI⟩).symm ▸ c0.isLt) := by
                  have h0lt : 0 < (kI.ctors[s]'hs_lt).size := by omega
                  simp [h0lt, c0]
                cases hmb : kProjMotiveBody pu p s kI (kI.ctors[s]'hs_lt)[0]! flsM fi with
                | none => rw [hmb] at hinf'; exact absurd hinf' storeM_fail_ne_some
                | some mb =>
                  rw [hmb] at hinf'; dsimp only at hinf'
                  obtain ⟨hchk, hinf1⟩ := storeM_guard_bind_eq_some hinf'
                  obtain ⟨vmaj, s3, hevMaj, hinf2⟩ := storeM_bind_eq_some hinf1
                  have hs3 := ih.eval_inv hs2 hevMaj
                  obtain ⟨rmaj, hrmaj, hdefMaj⟩ := ih.eval hs2 hΓ heDen hρ' hevMaj
                  have hfiValid : ∃ fieldIdx : Fin (ι.ctors ⟨s, hsI⟩ c0).nfields ⊕ Fin (ι.ctors ⟨s, hsI⟩ c0).nrecFields,
                      fi = Sum.map Fin.val Fin.val fieldIdx := by
                    have hcden := hden.ctors ⟨s, hsI⟩ c0
                    cases fi with
                    | inl fv =>
                      have hlt : fv < ((kI.ctors[s]'hs_lt)[0]!).ordinary.size := by
                        by_contra hge
                        unfold kProjMotiveBody at hmb
                        dsimp only at hmb
                        rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hmb
                        simp at hmb
                      exact ⟨.inl ⟨fv, by rw [← hcden.ordinarySize, ← hkcEq]; exact hlt⟩, rfl⟩
                    | inr rv =>
                      have hlt : rv < ((kI.ctors[s]'hs_lt)[0]!).recursive.size := by
                        by_contra hge
                        unfold kProjMotiveBody at hmb
                        dsimp only at hmb
                        rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hmb
                        simp at hmb
                      exact ⟨.inr ⟨rv, by rw [← hcden.recursiveSize, ← hkcEq]; exact hlt⟩, rfl⟩
                  obtain ⟨fieldIdx, rfl⟩ := hfiValid
                  obtain ⟨vP, hOK, _⟩ := checkGenericProj_sound (hi := hi) hE hka hpuPos hluU hlu hden
                    hcUnique hkcEq hlsI hdlsI fuel (fun m hm => ihAll m (Nat.le_of_lt hm)) fieldIdx hchk
                  have hmbDen := kProjMotiveBody_denotes (hi := hi) hluU hlu hden hkcEq hlsI hdlsI hmb
                    (by cases fieldIdx <;> exact hOK.earlier)
                  have hρmb : EnvRep E Γ (VEnv.mk (FLevel.params ℓ) (vmaj :: vpsM.toList.reverse))
                      (fun j => .param j) (Subst.extend psI rmaj) :=
                    (EnvRep.of_array (by simp [FLevel.params]) (fun j => FLevel.denotes_params j)
                      hpsI hdpsI).push hrmaj
                  obtain ⟨R, hRrep, hdefR⟩ := ih.eval hs3 hΓ hmbDen hρmb hinf2
                  have heTyI : E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ :
                      .ind η ⟨s, hsI⟩ (fun j => ⟦rlsI j⟧) psI hi.elim := by
                    have hisEq : isI = hi.elim := funext hi.elim
                    have h1 := (TypeEq.ofDefEq (hdefTm _ heTy.regular.choose_spec)).conv heTy
                    rwa [hisEq] at h1
                  have hB := hE.inductiveWF η
                  have ⟨ps₁', _, hps₁', _, _⟩ := Defeq.ind_inv heTyI.regular.choose_spec
                  have hpsu : ∀ q, E[Γ] ⊢ psI q : (E.get η).block.paramType (fun j => ⟦rlsI j⟧) psI q :=
                    fun q => hB.paramType_conv q hps₁'
                  have hmajEq := hdefMaj _ heTyI
                  have hprojTyR := hOK.hasType hE hpsu hmajEq.right
                  have hprojCongr := hOK.congr hE hpsu hmajEq
                  have hprojTy := (Defeq.retype hE hΓ hprojCongr.symm hprojTyR).right
                  have hsubEq : ((canonicalProjMotive E η ηU ⟨s, hsI⟩ c0 hi (fun j => ⟦rlsI j⟧) Subst.id fieldIdx).instL
                        fun j => ⟦(RawLevel.param : Fin ℓ → RawLevel ℓ) j⟧).subst (Subst.extend psI rmaj) =
                      (canonicalProjMotive E η ηU ⟨s, hsI⟩ c0 hi (fun j => ⟦rlsI j⟧) psI fieldIdx).inst rmaj := by
                    have hlp : (fun j : Fin ℓ => (⟦(RawLevel.param j : RawLevel ℓ)⟧ : Level ℓ)) = (Level.param : Param ℓ → Level ℓ) := rfl
                    rw [hlp]
                    change Expr.subst (Subst.extend psI rmaj)
                      ((canonicalProjMotive E η ηU ⟨s, hsI⟩ c0 hi (fun j => ⟦rlsI j⟧) Subst.id fieldIdx){(Level.param : Param ℓ → Level ℓ)}) = _
                    rw [Expr.instL_param, ← Expr.inst_subst_lift, canonicalProjMotive_subst]
                    rfl
                  have ⟨_, hRsort⟩ := hprojTy.regular
                  have hREq := hdefR _ (by rw [hsubEq]; exact hRsort)
                  rw [hsubEq] at hREq
                  subst hℓ
                  have hlsFn : (fun j : Fin ℓ₀ => (⟦ls j⟧ : Level ℓ₀)) = Level.param :=
                    funext fun j => hlsParam j
                  obtain ⟨τ, hτ⟩ := hsurj
                  let ps₀ : Fin ι.nparams → Expr ζ ℓ₀ k := fun q => (psI q).rename τ
                  have hps₀Eq : (fun q => (ps₀ q).subst σ) = psI := by
                    funext q
                    simp only [ps₀, Expr.rename_subst]
                    rw [show σ.precomp τ = Subst.id from funext hτ, Expr.subst_id]
                  refine ⟨canonicalProjTerm E η ηU ⟨s, hsI⟩ c0 hi (fun j => ⟦rlsI j⟧) vP ps₀ fieldIdx e', R,
                    .proj hsI hi hluU hlu rfl hOK heDen, hRrep, ?_⟩
                  have hinstTerm : (canonicalProjTerm E η ηU ⟨s, hsI⟩ c0 hi (fun j => ⟦rlsI j⟧) vP ps₀ fieldIdx e').instL
                      (fun j => ⟦ls j⟧) =
                      canonicalProjTerm E η ηU ⟨s, hsI⟩ c0 hi (fun j => ⟦rlsI j⟧) vP ps₀ fieldIdx e' := by
                    rw [hlsFn]; exact Expr.instL_param _
                  have heEq : (e'.instL fun j => ⟦ls j⟧).subst σ = e'.subst σ := by
                    rw [hlsFn]; exact congrArg (Expr.subst σ) (Expr.instL_param _)
                  rw [hinstTerm, canonicalProjTerm_subst, hps₀Eq]
                  rw [heEq] at hprojTy
                  exact (TypeEq.ofDefEq hREq).conv hprojTy
              | _ => exact absurd hinf' storeM_fail_ne_some
        | _ => exact absurd hinf storeM_fail_ne_some
      | _ => exact absurd hinf storeM_fail_ne_some
    | app f a =>
      obtain ⟨tf, s1, htf, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨ta, s2, hta, hinf⟩ := storeM_bind_eq_some hinf
      have hs1 := ih.infer_inv hst htf
      have hs2 := ih.infer_inv hs1 hta
      obtain ⟨f', Tf, hfDen, htfRep, hfTy⟩ := ih.infer hst hΓ hρ' hσ hℓ hlsParam hsurj htf
      obtain ⟨a', Ta, haDen, htaRep, haTy⟩ := ih.infer hs1 hΓ hρ' hσ hℓ hlsParam hsurj hta
      have hlamTypeCase : ∀ {vd : Val} {ρc : VEnv} {bodyc : KExpr} {D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
          {sA : Store},
          StoreInv E ℓ sA →
          Val.Rep E Γ (.lamType vd ρc bodyc) (.forallE D B) →
          E[Γ] ⊢ (f'.instL fun j => ⟦ls j⟧).subst σ : .forallE D B →
          (do
            StoreM.guardConv (convM kE ka ℓ fuel n ta vd)
            let va ← evalM kE ka ℓ fuel a (VEnv.mk flsρ vsρ)
            inferOnlyM kE ka ℓ fuel n bodyc (ρc.push va)) sA = some (vt, st') →
          ∃ (e' : Expr ζ ℓ₀ k) (T : Expr ζ ℓ n),
            KExpr.Denotes E ℓ₀ k (.app f a) e' ∧
            Val.Rep E Γ vt T ∧
            E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T := by
        intro vd ρc bodyc D B sA hsA hltRep hfPi hstep
        cases hltRep with | @lamType _ _ _ _ _ _ _ ls_c σ_c bodyc' hdom hρc hbodyc htyc =>
        obtain ⟨sB, hca, hstep⟩ := storeM_guardConv_bind_eq_some hstep
        obtain ⟨va, sC, hva, hstep⟩ := storeM_bind_eq_some hstep
        have hsB := ih.conv_inv hsA hca
        have hsC := ih.eval_inv hsB hva
        have ⟨_, hπ⟩ := hfPi.regular
        have ⟨⟨_, hD⟩, ⟨_, hB⟩⟩ := hπ.forallE_inv
        have ⟨_, hTaSort⟩ := haTy.regular
        have hconvEq := ih.conv hsA hΓ htaRep hdom hTaSort hD hca
        have haTy' : E[Γ] ⊢ (a'.instL fun j => ⟦ls j⟧).subst σ : D := (TypeEq.ofDefEq hconvEq).conv haTy
        obtain ⟨ra, hra, hdefa⟩ := ih.eval hsB hΓ haDen hρ' hva
        have haEq := hdefa _ haTy'
        have hbodyInst : E[Γ] ⊢ (bodyc'.instL fun j => ⟦ls_c j⟧).subst (Subst.extend σ_c ra) : B.inst ra := by
          rw [← Expr.inst_subst_lift]
          exact htyc.inst_congr haEq.right
        obtain ⟨R, hRrep, hRty⟩ := ih.inferOnly hsC hΓ hbodyc (hρc.push hra) ⟨B.inst ra, hbodyInst⟩ hstep
        have hBR : E[Γ] ⊢ B.inst ra ≡ R typ := Defeq.uniqTy hE hΓ hbodyInst hRty
        have happ : E[Γ] ⊢ .app ((f'.instL fun j => ⟦ls j⟧).subst σ) ((a'.instL fun j => ⟦ls j⟧).subst σ) :
            B.inst ((a'.instL fun j => ⟦ls j⟧).subst σ) :=
          Defeq.appDF hD hB hfPi haTy' (hB.inst_congr haTy')
        have hBcongr := hB.inst_congr haEq
        refine ⟨.app f' a', R, .app hfDen haDen, hRrep, ?_⟩
        simp only [Expr.instL, Expr.subst]
        exact ((TypeEq.ofDefEq hBcongr).trans hBR).conv happ
      match (generalizing := false) tf, htfRep, hinf with
      | .lamType vd ρc bodyc, htfRep, hinf =>
        cases htfRep with | lamType hdom hρc hbodyc htyc =>
        exact hlamTypeCase hs2 (.lamType hdom hρc hbodyc htyc) hfTy hinf
      | .sort _, htfRep, hinf | .lam _ _ _, htfRep, hinf | .pi _ _ _, htfRep, hinf | .neutral _ _, htfRep, hinf =>
        obtain ⟨wtf, s3, hwtf, hinf⟩ := storeM_bind_eq_some hinf
        have hs3 := ih.whnf_inv hs2 hwtf
        obtain ⟨rTf, hrTf, hdefTf⟩ := ih.whnf hs2 hΓ htfRep ⟨_, hfTy.regular.choose_spec⟩ hwtf
        have ⟨_, hTfSort⟩ := hfTy.regular
        have hfTy' : E[Γ] ⊢ (f'.instL fun j => ⟦ls j⟧).subst σ : rTf :=
          (TypeEq.ofDefEq (hdefTf _ hTfSort)).conv hfTy
        cases wtf with
        | lamType vd ρc bodyc =>
          cases hrTf with | lamType hdom hρc hbodyc htyc =>
          exact hlamTypeCase hs3 (.lamType hdom hρc hbodyc htyc) hfTy' hinf
        | pi domc ρc bodyc =>
          cases hrTf with | @pi _ _ _ _ _ ls_c σ_c _ bodyc' hρc hdomc hbodyc =>
          obtain ⟨vd, s4, hvd, hinf⟩ := storeM_bind_eq_some hinf
          obtain ⟨s5, hca, hinf⟩ := storeM_guardConv_bind_eq_some hinf
          obtain ⟨va, s6, hva, hinf⟩ := storeM_bind_eq_some hinf
          have hs4 := ih.eval_inv hs3 hvd
          have hs5 := ih.conv_inv hs4 hca
          have hs6 := ih.eval_inv hs5 hva
          have ⟨_, hπ⟩ := hfTy'.regular
          have ⟨⟨uD, hD⟩, ⟨uB, hB⟩⟩ := hπ.forallE_inv
          obtain ⟨rD, hrD, hdefD⟩ := ih.eval hs3 hΓ hdomc hρc hvd
          have hDEq := hdefD _ hD
          have ⟨_, hTaSort⟩ := haTy.regular
          have hconvEq := ih.conv hs4 hΓ htaRep hrD hTaSort hDEq.right hca
          have haTy' : E[Γ] ⊢ (a'.instL fun j => ⟦ls j⟧).subst σ : _ :=
            ((TypeEq.ofDefEq hconvEq).trans (.ofDefEq hDEq.symm)).conv haTy
          obtain ⟨ra, hra, hdefa⟩ := ih.eval hs5 hΓ haDen hρ' hva
          have haEq := hdefa _ haTy'
          obtain ⟨R, hRrep, hdefR⟩ := ih.eval hs6 hΓ hbodyc (hρc.push hra) hinf
          have hBcongr := hB.inst_congr haEq
          have hBsub : (bodyc'.instL fun j => ⟦ls_c j⟧).subst (Subst.extend σ_c ra) =
              ((bodyc'.instL fun j => ⟦ls_c j⟧).subst σ_c.lift).inst ra :=
            (Expr.inst_subst_lift _ _ _).symm
          have hREq := hdefR (.sort uB) (hBsub.symm ▸ hBcongr.right)
          have happ : E[Γ] ⊢ .app ((f'.instL fun j => ⟦ls j⟧).subst σ) ((a'.instL fun j => ⟦ls j⟧).subst σ) : _ :=
            Defeq.appDF hD hB hfTy' haTy' (hB.inst_congr haTy')
          refine ⟨.app f' a', R, .app hfDen haDen, hRrep, ?_⟩
          simp only [Expr.instL, Expr.subst]
          exact ((TypeEq.ofDefEq hBcongr).trans (.ofDefEq (hBsub ▸ hREq))).conv happ
        | _ => exact absurd hinf storeM_fail_ne_some
    | lam dom body =>
      obtain ⟨td, s1, htd, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨wtd, s2, hwtd, hinf⟩ := storeM_bind_eq_some hinf
      have hs1 := ih.infer_inv hst htd
      have hs2 := ih.whnf_inv hs1 hwtd
      cases wtd with
      | sort u =>
        obtain ⟨vd, s3, hvd, hinf⟩ := storeM_bind_eq_some hinf
        obtain ⟨tb, s4, htb, hinf⟩ := storeM_bind_eq_some hinf
        obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
        have hs3 := ih.eval_inv hs2 hvd
        obtain ⟨dom', Td, hdomDen, htdRep, hdomTy⟩ := ih.infer hst hΓ hρ' hσ hℓ hlsParam hsurj htd
        obtain ⟨rTd, hrTd, hdefTd⟩ := ih.whnf hs1 hΓ htdRep ⟨_, hdomTy.regular.choose_spec⟩ hwtd
        cases hrTd with | sort hu =>
        have hdomSort : E[Γ] ⊢ (dom'.instL fun j => ⟦ls j⟧).subst σ : .sort ⟦_⟧ :=
          (TypeEq.ofDefEq (hdefTd _ hdomTy.regular.choose_spec)).conv hdomTy
        obtain ⟨rD, hrD, hdefD⟩ := ih.eval hs2 hΓ hdomDen hρ' hvd
        have hDEq := hdefD _ hdomSort
        have hΓ' : E[Γ.snoc rD] ⊢ ok := hΓ.snoc ⟨_, hDEq.right⟩
        have hρ_lift := envRep_lift_var hρ' hrD (.ofDefEq hDEq.right)
        have hσ_lift := envTyped_lift hΓ' hσ
        have hsurj_lift : ∃ τ' : Ren (n + 1) (k + 1), ∀ j : Var (n + 1), σ.lift (τ' j) = .var j := by
          obtain ⟨τ, hτ⟩ := hsurj
          refine ⟨τ.lift, fun j => ?_⟩
          cases j using Fin.lastCases with
          | last => simp [Ren.lift, Subst.lift_last]
          | cast v => simp [Ren.lift, Subst.lift_castSucc, hτ v, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]
        obtain ⟨body', B, hbodyDen, _, hbodyTy⟩ := ih.infer hs3 hΓ' hρ_lift hσ_lift hℓ hlsParam hsurj_lift htb
        have hbodyTy' : E[Γ.snoc ((dom'.instL fun j => ⟦ls j⟧).subst σ)] ⊢
            (body'.instL fun j => ⟦ls j⟧).subst σ.lift : B :=
          Defeq.snocConv hDEq.symm hbodyTy
        have ⟨uB, hBsort⟩ := hbodyTy.regular
        have hBsort' : E[Γ.snoc ((dom'.instL fun j => ⟦ls j⟧).subst σ)] ⊢ B : .sort uB :=
          Defeq.snocConv hDEq.symm hBsort
        have hlamTy := Defeq.lamDF hDEq hBsort' hBsort hbodyTy' hbodyTy
        have hπEq := Defeq.forallEDF hDEq hBsort' hBsort
        refine ⟨.lam dom' body', .forallE rD B, .lam hdomDen hbodyDen,
          .lamType hrD hρ' hbodyDen hbodyTy, ?_⟩
        simp only [Expr.instL, Expr.subst]
        exact (TypeEq.ofDefEq hπEq).conv hlamTy.left
      | _ => exact absurd hinf storeM_fail_ne_some
    | forallE dom body =>
      obtain ⟨td, s1, htd, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨wtd, s2, hwtd, hinf⟩ := storeM_bind_eq_some hinf
      have hs1 := ih.infer_inv hst htd
      have hs2 := ih.whnf_inv hs1 hwtd
      cases wtd with
      | sort u =>
        obtain ⟨vd, s3, hvd, hinf⟩ := storeM_bind_eq_some hinf
        obtain ⟨tb, s4, htb, hinf⟩ := storeM_bind_eq_some hinf
        obtain ⟨wtb, s5, hwtb, hinf⟩ := storeM_bind_eq_some hinf
        have hs3 := ih.eval_inv hs2 hvd
        have hs4 := ih.infer_inv hs3 htb
        cases wtb with
        | sort w =>
          obtain ⟨rfl, _⟩ := storeM_pure_eq_some hinf
          obtain ⟨dom', Td, hdomDen, htdRep, hdomTy⟩ := ih.infer hst hΓ hρ' hσ hℓ hlsParam hsurj htd
          obtain ⟨rTd, hrTd, hdefTd⟩ := ih.whnf hs1 hΓ htdRep ⟨_, hdomTy.regular.choose_spec⟩ hwtd
          cases hrTd with | sort hu =>
          have hdomSort : E[Γ] ⊢ (dom'.instL fun j => ⟦ls j⟧).subst σ : .sort ⟦_⟧ :=
            (TypeEq.ofDefEq (hdefTd _ hdomTy.regular.choose_spec)).conv hdomTy
          obtain ⟨rD, hrD, hdefD⟩ := ih.eval hs2 hΓ hdomDen hρ' hvd
          have hDEq := hdefD _ hdomSort
          have hΓ' : E[Γ.snoc rD] ⊢ ok := hΓ.snoc ⟨_, hDEq.right⟩
          have hsurj_lift : ∃ τ' : Ren (n + 1) (k + 1), ∀ j : Var (n + 1), σ.lift (τ' j) = .var j := by
            obtain ⟨τ, hτ⟩ := hsurj
            refine ⟨τ.lift, fun j => ?_⟩
            cases j using Fin.lastCases with
            | last => simp [Ren.lift, Subst.lift_last]
            | cast v => simp [Ren.lift, Subst.lift_castSucc, hτ v, Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom]
          obtain ⟨body', Tb, hbodyDen, htbRep, hbodyTy⟩ := ih.infer hs3 hΓ' (envRep_lift_var hρ' hrD (.ofDefEq hDEq.right)) (envTyped_lift hΓ' hσ) hℓ hlsParam hsurj_lift htb
          obtain ⟨rTb, hrTb, hdefTb⟩ := ih.whnf hs4 hΓ' htbRep ⟨_, hbodyTy.regular.choose_spec⟩ hwtb
          cases hrTb with | sort hw =>
          have hbodySort : E[Γ.snoc rD] ⊢ (body'.instL fun j => ⟦ls j⟧).subst σ.lift : .sort ⟦_⟧ :=
            (TypeEq.ofDefEq (hdefTb _ hbodyTy.regular.choose_spec)).conv hbodyTy
          have hbodySort' : E[Γ.snoc ((dom'.instL fun j => ⟦ls j⟧).subst σ)] ⊢
              (body'.instL fun j => ⟦ls j⟧).subst σ.lift : .sort ⟦_⟧ :=
            Defeq.snocConv hDEq.symm hbodySort
          refine ⟨.forallE dom' body', .sort ⟦RawLevel.imax _ _⟧, .forallE hdomDen hbodyDen,
            .sort (.imax hu hw), ?_⟩
          simp only [Expr.instL, Expr.subst]
          exact Defeq.forallEDF hdomSort hbodySort' hbodySort'
        | _ => exact absurd hinf storeM_fail_ne_some
      | _ => exact absurd hinf storeM_fail_ne_some
    | letE ty val body =>
      obtain ⟨tty, s1, htty, hinf⟩ := storeM_bind_eq_some hinf
      obtain ⟨wtty, s2, hwtty, hinf⟩ := storeM_bind_eq_some hinf
      have hs1 := ih.infer_inv hst htty
      have hs2 := ih.whnf_inv hs1 hwtty
      cases wtty with
      | sort _ =>
        obtain ⟨vty, s3, hvty, hinf⟩ := storeM_bind_eq_some hinf
        obtain ⟨tval, s4, htval, hinf⟩ := storeM_bind_eq_some hinf
        obtain ⟨s5, hcval, hinf⟩ := storeM_guardConv_bind_eq_some hinf
        obtain ⟨vval, s6, hvval, hinf⟩ := storeM_bind_eq_some hinf
        have hs3 := ih.eval_inv hs2 hvty
        have hs4 := ih.infer_inv hs3 htval
        have hs5 := ih.conv_inv hs4 hcval
        have hs6 := ih.eval_inv hs5 hvval
        obtain ⟨ty', Tty, htyDen, httyRep, htyTy⟩ := ih.infer hst hΓ hρ' hσ hℓ hlsParam hsurj htty
        obtain ⟨rTty, hrTty, hdefTty⟩ := ih.whnf hs1 hΓ httyRep ⟨_, htyTy.regular.choose_spec⟩ hwtty
        cases hrTty with | sort _ =>
        have htySort : E[Γ] ⊢ (ty'.instL fun j => ⟦ls j⟧).subst σ : .sort ⟦_⟧ :=
          (TypeEq.ofDefEq (hdefTty _ htyTy.regular.choose_spec)).conv htyTy
        obtain ⟨rTy, hrTy, hdefTy⟩ := ih.eval hs2 hΓ htyDen hρ' hvty
        have hTyEq := hdefTy _ htySort
        obtain ⟨val', Tval, hvalDen, htvalRep, hvalTy⟩ := ih.infer hs3 hΓ hρ' hσ hℓ hlsParam hsurj htval
        have hvalTy' : E[Γ] ⊢ (val'.instL fun j => ⟦ls j⟧).subst σ : (ty'.instL fun j => ⟦ls j⟧).subst σ :=
          ((TypeEq.ofDefEq (ih.conv hs4 hΓ htvalRep hrTy hvalTy.regular.choose_spec hTyEq.right hcval)).trans
            (.ofDefEq hTyEq.symm)).conv hvalTy
        obtain ⟨rVal, hrVal, hdefVal⟩ := ih.eval hs5 hΓ hvalDen hρ' hvval
        have hValEq := hdefVal _ hvalTy'
        have hsurj_ext : ∃ τ' : Ren n (k + 1), ∀ j : Var n, (σ.extend rVal) (τ' j) = .var j := by
          obtain ⟨τ, hτ⟩ := hsurj
          exact ⟨fun j => (τ j).castSucc, fun j => by rw [Subst.extend_castSucc, hτ j]⟩
        obtain ⟨body', R, hbodyDen, hvtRep, hbodyTy⟩ :=
          ih.infer hs6 hΓ (hρ'.push hrVal) (hσ.extend hValEq.right) hℓ hlsParam hsurj_ext hinf
        have hbodyV : E[Γ] ⊢ ((body'.instL fun j => ⟦ls j⟧).subst σ.lift).inst ((val'.instL fun j => ⟦ls j⟧).subst σ) : R := by
          rw [Expr.inst_subst_lift]
          have hcongr : E[Γ] ⊢ (body'.instL fun j => ⟦ls j⟧).subst (σ.extend rVal) ≡
              (body'.instL fun j => ⟦ls j⟧).subst (σ.extend ((val'.instL fun j => ⟦ls j⟧).subst σ)) : R := by
            refine Defeq.subst_congr_or_eq hE hΓ ?_ hbodyTy
            intro w
            cases w using Fin.lastCases with
            | last => exact .inr ⟨_, by simpa using hValEq.symm⟩
            | cast v => exact .inl (by simp)
          exact hcongr.right
        have ⟨_, hRsort⟩ := hbodyV.regular
        refine ⟨.letE ty' val' body', R, .letE htyDen hvalDen hbodyDen, hvtRep, ?_⟩
        simp only [Expr.instL, Expr.subst]
        exact (Defeq.zeta htySort hvalTy' hRsort hbodyV).left
      | _ => exact absurd hinf storeM_fail_ne_some

/-! ### Mutual Fuel Induction & Public Stage 1 + Stage 3 Soundness Theorems -/

private theorem fuelSound_strong {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) :
    ∀ (fuel : Nat) (m : Nat), m ≤ fuel → FuelSound kE ka E ℓ m
  | 0, m, hm => by
    have h0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst h0
    exact
      ⟨fun _ h => by simp [evalM] at h,
       fun _ h => by simp [applyM] at h,
       fun _ h => by simp [whnfM] at h,
       fun _ h => by simp [inferValM] at h,
       fun _ h => by simp [inferOnlyM] at h,
       fun hst h => by
         simp only [convM, Prod.mk.injEq] at h
         obtain ⟨rfl, rfl⟩ := h
         exact ⟨hst, fun hf => by cases hf⟩,
       fun _ h => by simp [quoteM] at h,
       fun _ h => by simp [inferM] at h⟩
  | fuel + 1, m, hm => by
    by_cases hlt : m ≤ fuel
    · exact fuelSound_strong (ℓ := ℓ) hE hkE hka fuel m hlt
    · have hmEq : m = fuel + 1 := by omega
      subst hmEq
      have ihAll := fuelSound_strong (ℓ := ℓ) hE hkE hka fuel
      have ih := ihAll fuel (Nat.le_refl fuel)
      exact
        ⟨eval_step hE ih,
         apply_step hE ih,
         whnf_step hE hkE hka ih,
         inferVal_step hE hkE hka ih,
         inferOnly_step hE hkE hka ih,
         conv_step hE hkE ih,
         quote_step hE hkE ih,
         infer_step hE hkE hka ihAll⟩

private theorem fuelSound_ind {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ : Nat}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (fuel : Nat) :
    FuelSound kE ka E ℓ fuel :=
  fuelSound_strong hE hkE hka fuel fuel (Nat.le_refl fuel)

/-! #### Memoised (`Store`-threading) soundness theorems -/

/-- Soundness of memoised value evaluation (`evalM`). -/
theorem evalM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    {Γ : Ctx ζ ℓ 0 n} {e : KExpr} {e' : Expr ζ ℓ₀ k}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {v : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (he : KExpr.Denotes E ℓ₀ k e e') (hρ : EnvRep E Γ ρ ls σ)
    (hev : evalM kE ka ℓ fuel e ρ st = some (v, st')) :
    StoreInv E ℓ st' ∧
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ v r ∧
        ∀ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T →
          E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ ≡ r : T :=
  ⟨(fuelSound_ind hE hkE hka fuel).eval_inv hst hev,
   (fuelSound_ind hE hkE hka fuel).eval hst hΓ he hρ hev⟩

/-- Soundness of stateful value application (`applyM`). -/
theorem applyM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {vf va vr : Val} {f a : Expr ζ ℓ n} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hf : Val.Rep E Γ vf f) (ha : Val.Rep E Γ va a)
    (happ : applyM kE ka ℓ fuel vf va st = some (vr, st')) :
    StoreInv E ℓ st' ∧
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ vr r ∧
        ∀ T, E[Γ] ⊢ .app f a : T → E[Γ] ⊢ .app f a ≡ r : T :=
  ⟨(fuelSound_ind hE hkE hka fuel).apply_inv hst happ,
   (fuelSound_ind hE hkE hka fuel).apply hst hΓ hf ha happ⟩

/-- Soundness of memoised weak-head normalization (`whnfM`). -/
theorem whnfM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat} {unfoldDelta : Bool}
    {Γ : Ctx ζ ℓ 0 n} {v w : Val} {e : Expr ζ ℓ n} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (hw : whnfM kE ka ℓ fuel unfoldDelta n v st = some (w, st')) :
    StoreInv E ℓ st' ∧
      ∃ r : Expr ζ ℓ n,
        Val.Rep E Γ w r ∧
        ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T :=
  ⟨(fuelSound_ind hE hkE hka fuel).whnf_inv hst hw,
   (fuelSound_ind hE hkE hka fuel).whnf hst hΓ hv ht hw⟩

/-- Soundness of memoised value type inference (`inferValM`). -/
theorem inferValM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {v vt : Val} {e : Expr ζ ℓ n} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (hinf : inferValM kE ka ℓ fuel n v st = some (vt, st')) :
    StoreInv E ℓ st' ∧
      ∃ T : Expr ζ ℓ n, Val.Rep E Γ vt T ∧ E[Γ] ⊢ e : T :=
  ⟨(fuelSound_ind hE hkE hka fuel).inferVal_inv hst hinf,
   (fuelSound_ind hE hkE hka fuel).inferVal hst hΓ hv ht hinf⟩

/-- Soundness of memoised unchecked type inference on well-typed expressions (`inferOnlyM`). -/
theorem inferOnlyM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    {Γ : Ctx ζ ℓ 0 n} {e : KExpr} {e' : Expr ζ ℓ₀ k}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {vt : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (he : KExpr.Denotes E ℓ₀ k e e') (hρ : EnvRep E Γ ρ ls σ)
    (ht : ∃ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T)
    (hinf : inferOnlyM kE ka ℓ fuel n e ρ st = some (vt, st')) :
    StoreInv E ℓ st' ∧
      ∃ T : Expr ζ ℓ n, Val.Rep E Γ vt T ∧ E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T :=
  ⟨(fuelSound_ind hE hkE hka fuel).inferOnly_inv hst hinf,
   (fuelSound_ind hE hkE hka fuel).inferOnly hst hΓ he hρ ht hinf⟩

/-- Soundness of memoised strong definitional equality on values (`convM`), preserving `StoreInv`
even when returning `false`. -/
theorem convM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {v₁ v₂ : Val} {res : Bool} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (hconv : convM kE ka ℓ fuel n v₁ v₂ st = (res, st')) :
    StoreInv E ℓ st' ∧ (res = true → ConvPost E ℓ n v₁ v₂) :=
  (fuelSound_ind hE hkE hka fuel).2.2.2.2.2.1 hst hconv

/-- Soundness of memoised type conversion on values (`convTypesM`). -/
theorem convTypesM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {v₁ v₂ : Val} {A B : Expr ζ ℓ n} {u₁ u₂ : Level ℓ} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hv₁ : Val.Rep E Γ v₁ A) (hv₂ : Val.Rep E Γ v₂ B)
    (hA : E[Γ] ⊢ A : .sort u₁) (hB : E[Γ] ⊢ B : .sort u₂)
    (hconv : convTypesM kE ka ℓ fuel n v₁ v₂ st = (true, st')) :
    StoreInv E ℓ st' ∧ (E[Γ] ⊢ A ≡ B typ) :=
  have ⟨hs', hpost⟩ := convM_sound hE hkE hka hst hconv
  ⟨hs', .ofDefEq (hpost rfl hΓ hv₁ hv₂ hA hB)⟩

/-- Soundness of stateful value readback (`quoteM`). -/
theorem quoteM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {v : Val} {e : Expr ζ ℓ n} {ke : KExpr} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (hq : quoteM kE ka ℓ fuel n v st = some (ke, st')) :
    StoreInv E ℓ st' ∧
      ∃ r : Expr ζ ℓ n,
        KExpr.Denotes E ℓ n ke r ∧
        ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T :=
  ⟨(fuelSound_ind hE hkE hka fuel).quote_inv hst hq,
   (fuelSound_ind hE hkE hka fuel).quote hst hΓ hv ht hq⟩

/-- Soundness of memoised full type inference (`inferM`) under `EnvTyped`. -/
theorem inferM_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    {Γ : Ctx ζ ℓ 0 n} {e : KExpr}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {vt : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st) (hΓ : E[Γ] ⊢ ok)
    (hρ : EnvRep E Γ ρ ls σ) (hσ : EnvTyped E Γ σ)
    (hinf : inferM kE ka ℓ fuel n e ρ st = some (vt, st'))
    (hℓ : ℓ₀ = ℓ)
    (hls : ∀ j : Fin ℓ₀, (⟦ls j⟧ : Level ℓ) = Level.param (j.cast hℓ))
    (hsurj : ∃ τ : Ren n k, ∀ j : Var n, σ (τ j) = .var j) :
    StoreInv E ℓ st' ∧
      ∃ (e' : Expr ζ ℓ₀ k) (T : Expr ζ ℓ n),
        KExpr.Denotes E ℓ₀ k e e' ∧
        Val.Rep E Γ vt T ∧
        E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T :=
  ⟨(fuelSound_ind hE hkE hka fuel).infer_inv hst hinf,
   (fuelSound_ind hE hkE hka fuel).infer hst hΓ hρ hσ hℓ hls hsurj hinf⟩

/-! #### Store-invariant preservation theorems (context-free) -/

theorem evalM_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {e : KExpr} {ρ : VEnv} {v : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (h : evalM kE ka ℓ fuel e ρ st = some (v, st')) : StoreInv E ℓ st' :=
  (fuelSound_ind hE hkE hka fuel).eval_inv hst h

theorem applyM_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel : Nat}
    {vf va vr : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (h : applyM kE ka ℓ fuel vf va st = some (vr, st')) : StoreInv E ℓ st' :=
  (fuelSound_ind hE hkE hka fuel).apply_inv hst h

theorem whnfM_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat} {unfoldDelta : Bool}
    {v w : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (h : whnfM kE ka ℓ fuel unfoldDelta n v st = some (w, st')) : StoreInv E ℓ st' :=
  (fuelSound_ind hE hkE hka fuel).whnf_inv hst h

theorem inferValM_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {v vt : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (h : inferValM kE ka ℓ fuel n v st = some (vt, st')) : StoreInv E ℓ st' :=
  (fuelSound_ind hE hkE hka fuel).inferVal_inv hst h

theorem inferOnlyM_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {e : KExpr} {ρ : VEnv} {vt : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (h : inferOnlyM kE ka ℓ fuel n e ρ st = some (vt, st')) : StoreInv E ℓ st' :=
  (fuelSound_ind hE hkE hka fuel).inferOnly_inv hst h

theorem convM_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {v₁ v₂ : Val} {res : Bool} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (h : convM kE ka ℓ fuel n v₁ v₂ st = (res, st')) : StoreInv E ℓ st' :=
  (fuelSound_ind hE hkE hka fuel).conv_inv hst h

theorem quoteM_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {v : Val} {ke : KExpr} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (h : quoteM kE ka ℓ fuel n v st = some (ke, st')) : StoreInv E ℓ st' :=
  (fuelSound_ind hE hkE hka fuel).quote_inv hst h

theorem inferM_inv {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {e : KExpr} {ρ : VEnv} {vt : Val} {st st' : Store}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hst : StoreInv E ℓ st)
    (h : inferM kE ka ℓ fuel n e ρ st = some (vt, st')) : StoreInv E ℓ st' :=
  (fuelSound_ind hE hkE hka fuel).infer_inv hst h

/-! #### Pure entry-point soundness theorems (starting from `Store.empty`) -/

/-- Soundness of value evaluation (`eval`). -/
theorem eval_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    {Γ : Ctx ζ ℓ 0 n} {e : KExpr} {e' : Expr ζ ℓ₀ k}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {v : Val}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hΓ : E[Γ] ⊢ ok)
    (he : KExpr.Denotes E ℓ₀ k e e') (hρ : EnvRep E Γ ρ ls σ)
    (hev : eval kE ℓ fuel e ρ ka = some v) :
    ∃ r : Expr ζ ℓ n,
      Val.Rep E Γ v r ∧
      ∀ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T →
        E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ ≡ r : T := by
  unfold eval at hev
  rw [Option.map_eq_some_iff] at hev
  obtain ⟨⟨v', st'⟩, hev', rfl⟩ := hev
  exact (evalM_sound hE hkE hka (StoreInv.empty E ℓ) hΓ he hρ hev').2

/-- Soundness of value application (`apply`). -/
theorem apply_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {vf va vr : Val} {f a : Expr ζ ℓ n}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hΓ : E[Γ] ⊢ ok)
    (hf : Val.Rep E Γ vf f) (ha : Val.Rep E Γ va a)
    (happ : apply kE ℓ fuel vf va ka = some vr) :
    ∃ r : Expr ζ ℓ n,
      Val.Rep E Γ vr r ∧
      ∀ T, E[Γ] ⊢ .app f a : T → E[Γ] ⊢ .app f a ≡ r : T := by
  unfold apply at happ
  rw [Option.map_eq_some_iff] at happ
  obtain ⟨⟨vr', st'⟩, happ', rfl⟩ := happ
  exact (applyM_sound hE hkE hka (StoreInv.empty E ℓ) hΓ hf ha happ').2

/-- Soundness of weak-head normalization (`whnf`). -/
theorem whnf_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat} {unfoldDelta : Bool}
    {Γ : Ctx ζ ℓ 0 n} {v w : Val} {e : Expr ζ ℓ n}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hΓ : E[Γ] ⊢ ok)
    (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (hw : whnf kE ℓ fuel unfoldDelta n v ka = some w) :
    ∃ r : Expr ζ ℓ n,
      Val.Rep E Γ w r ∧
      ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T := by
  unfold whnf at hw
  rw [Option.map_eq_some_iff] at hw
  obtain ⟨⟨w', st'⟩, hw', rfl⟩ := hw
  exact (whnfM_sound hE hkE hka (StoreInv.empty E ℓ) hΓ hv ht hw').2

/-- Soundness of value type inference (`inferVal`). -/
theorem inferVal_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {v vt : Val} {e : Expr ζ ℓ n}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hΓ : E[Γ] ⊢ ok)
    (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (hinf : inferVal kE ℓ fuel n v ka = some vt) :
    ∃ T : Expr ζ ℓ n,
      Val.Rep E Γ vt T ∧ E[Γ] ⊢ e : T := by
  unfold inferVal at hinf
  rw [Option.map_eq_some_iff] at hinf
  obtain ⟨⟨vt', st'⟩, hinf', rfl⟩ := hinf
  exact (inferValM_sound hE hkE hka (StoreInv.empty E ℓ) hΓ hv ht hinf').2

/-- Soundness of unchecked type inference on well-typed expressions (`inferOnly`). -/
theorem inferOnly_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    {Γ : Ctx ζ ℓ 0 n} {e : KExpr} {e' : Expr ζ ℓ₀ k}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {vt : Val}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hΓ : E[Γ] ⊢ ok)
    (he : KExpr.Denotes E ℓ₀ k e e') (hρ : EnvRep E Γ ρ ls σ)
    (ht : ∃ T, E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T)
    (hinf : inferOnly kE ℓ fuel n e ρ ka = some vt) :
    ∃ T : Expr ζ ℓ n,
      Val.Rep E Γ vt T ∧ E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T := by
  unfold inferOnly at hinf
  rw [Option.map_eq_some_iff] at hinf
  obtain ⟨⟨vt', st'⟩, hinf', rfl⟩ := hinf
  exact (inferOnlyM_sound hE hkE hka (StoreInv.empty E ℓ) hΓ he hρ ht hinf').2

/-- Soundness of strong definitional equality on values (`conv`). -/
theorem conv_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {v₁ v₂ : Val} {e₁ e₂ T₁ T₂ : Expr ζ ℓ n}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hΓ : E[Γ] ⊢ ok)
    (hv₁ : Val.Rep E Γ v₁ e₁) (hv₂ : Val.Rep E Γ v₂ e₂)
    (ht₁ : E[Γ] ⊢ e₁ : T₁) (ht₂ : E[Γ] ⊢ e₂ : T₂)
    (hconv : conv kE ℓ fuel n v₁ v₂ ka = true) :
    E[Γ] ⊢ e₁ ≡ e₂ : T₁ := by
  unfold conv at hconv
  cases hc : convM kE ka ℓ fuel n v₁ v₂ Store.empty with
  | mk b st' =>
    rw [hc] at hconv; dsimp only at hconv; subst hconv
    exact (convM_sound hE hkE hka (StoreInv.empty E ℓ) hc).2 rfl hΓ hv₁ hv₂ ht₁ ht₂

/-- Soundness of type conversion on values (`convTypes`, `TypeEqSpec`). -/
theorem convTypes_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {v₁ v₂ : Val} {A B : Expr ζ ℓ n} {u₁ u₂ : Level ℓ}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hΓ : E[Γ] ⊢ ok)
    (hv₁ : Val.Rep E Γ v₁ A) (hv₂ : Val.Rep E Γ v₂ B)
    (hA : E[Γ] ⊢ A : .sort u₁) (hB : E[Γ] ⊢ B : .sort u₂)
    (hconv : convTypes kE ℓ fuel n v₁ v₂ ka = true) :
    E[Γ] ⊢ A ≡ B typ :=
  .ofDefEq (conv_sound hE hkE hka hΓ hv₁ hv₂ hA hB hconv)

/-- Soundness of value readback (`quote`). -/
theorem quote_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {v : Val} {e : Expr ζ ℓ n} {ke : KExpr}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hΓ : E[Γ] ⊢ ok)
    (hv : Val.Rep E Γ v e) (ht : ∃ T, E[Γ] ⊢ e : T)
    (hq : quote kE ℓ fuel n v ka = some ke) :
    ∃ r : Expr ζ ℓ n,
      KExpr.Denotes E ℓ n ke r ∧
      ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ e ≡ r : T := by
  unfold quote at hq
  rw [Option.map_eq_some_iff] at hq
  obtain ⟨⟨ke', st'⟩, hq', rfl⟩ := hq
  exact (quoteM_sound hE hkE hka (StoreInv.empty E ℓ) hΓ hv ht hq').2

/-- Soundness of full type inference (`infer`) under `EnvTyped`. -/
theorem infer_sound {ζ : Sigs} {kE : KEnv} {ka : KAccel} {E : Env ζ} {ℓ fuel n ℓ₀ k : Nat}
    {Γ : Ctx ζ ℓ 0 n} {e : KExpr}
    {ρ : VEnv} {ls : Fin ℓ₀ → RawLevel ℓ} {σ : Subst ζ ℓ k n} {vt : Val}
    (hE : EnvWF E) (hkE : KEnv.Denotes kE E) (hka : ka.Valid E) (hΓ : E[Γ] ⊢ ok)
    (hρ : EnvRep E Γ ρ ls σ) (hσ : EnvTyped E Γ σ)
    (hinf : infer kE ℓ fuel n e ρ ka = some vt)
    (hℓ : ℓ₀ = ℓ)
    (hls : ∀ j : Fin ℓ₀, (⟦ls j⟧ : Level ℓ) = Level.param (j.cast hℓ))
    (hsurj : ∃ τ : Ren n k, ∀ j : Var n, σ (τ j) = .var j) :
    ∃ (e' : Expr ζ ℓ₀ k) (T : Expr ζ ℓ n),
      KExpr.Denotes E ℓ₀ k e e' ∧
      Val.Rep E Γ vt T ∧
      E[Γ] ⊢ (e'.instL fun j => ⟦ls j⟧).subst σ : T := by
  unfold infer at hinf
  rw [Option.map_eq_some_iff] at hinf
  obtain ⟨⟨vt', st'⟩, hinf', rfl⟩ := hinf
  exact (inferM_sound hE hkE hka (StoreInv.empty E ℓ) hΓ hρ hσ hinf' hℓ hls hsurj).2

end Metalean.Checker.Value
