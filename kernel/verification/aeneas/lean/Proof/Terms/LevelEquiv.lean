import Proof.Terms.Instantiation

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Terms

/-- The canonical closed level denoting a natural number. -/
def numeralLevel : Nat → ConLeche.Level
  | 0 => .zero
  | n + 1 => .succ (numeralLevel n)

/-- Expression syntax with every universe replaced by its value at a valuation, including free-local annotations. -/
def evalLevels (φ : ConLeche.Name → Nat) : ConLeche.Expr → ConLeche.Expr
  | .sort u => .sort (numeralLevel (u.eval φ))
  | .const n us => .const n (us.map fun u => numeralLevel (u.eval φ))
  | .fvar i ty => .fvar i (evalLevels φ ty)
  | .app a b => .app (evalLevels φ a) (evalLevels φ b)
  | .lam a b => .lam (evalLevels φ a) (evalLevels φ b)
  | .forallE a b => .forallE (evalLevels φ a) (evalLevels φ b)
  | .letE a v b => .letE (evalLevels φ a) (evalLevels φ v) (evalLevels φ b)
  | .proj n i a => .proj n i (evalLevels φ a)
  | e => e

/-- The expression's explicit universes depend only on its declared parameter names. -/
def UniverseSupported (parameters : List ConLeche.Name) (expression : ConLeche.Expr) : Prop :=
  ∀ left right : ConLeche.Name → Nat, (∀ parameter ∈ parameters, left parameter = right parameter) →
    evalLevels left expression = evalLevels right expression

/-- Equal expression structure and equal universe values at every valuation. -/
def LevelEquiv (a b : ConLeche.Expr) : Prop := ∀ φ, evalLevels φ a = evalLevels φ b

theorem LevelEquiv.refl (a : ConLeche.Expr) : LevelEquiv a a := fun _ => rfl

theorem LevelEquiv.symm {a b} (h : LevelEquiv a b) : LevelEquiv b a := fun φ => (h φ).symm

theorem LevelEquiv.trans {a b c} (h : LevelEquiv a b) (h' : LevelEquiv b c) : LevelEquiv a c :=
  fun φ => (h φ).trans (h' φ)

/-- A whole-term reading that admits universe simplification. -/
def EvalExprReads (t : term.Terms) (env : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (i : U32) (x : ConLeche.Expr) : Prop :=
  ∃ y, ExprReads t env locals i y ∧ LevelEquiv y x

theorem EvalExprReads.of_reads {t env locals i x} (h : ExprReads t env locals i x) :
    EvalExprReads t env locals i x := ⟨x, h, .refl _⟩

theorem EvalExprReads.mono {t t' env env' locals i x}
    (h : EvalExprReads t env locals i x) (he : ReadingExtends t t' env env') :
    EvalExprReads t' env' locals i x := ⟨h.choose, h.choose_spec.1.mono he, h.choose_spec.2⟩

/-- Stored declarations read without any reachable `Free` node. -/
theorem ExprReads.noLocals_hasFvar {t env i x} (h : ExprReads t env noLocals i x) :
    x.hasFvar = false := by
  induction h <;> simp_all [ConLeche.Expr.hasFvar, noLocals]

/-- Level substitution is syntactically the identity on parameter-free terms without free locals. -/
theorem instantiateLevelParams_nonpolymorphic {x : ConLeche.Expr}
    (hf : x.hasFvar = false) (hp : storedHasLevelParam x = false)
    (ps : List ConLeche.Name) (us : List ConLeche.Level) :
    x.instantiateLevelParams ps us = x := by
  induction x <;> simp_all [storedHasLevelParam, ConLeche.Expr.hasFvar,
    ConLeche.Expr.instantiateLevelParams]
  · exact ConLeche.Level.subst_eq_self hp
  · rename_i nm levels
    have he : ∀ u ∈ levels, ConLeche.Level.subst ps us u = u :=
      fun u hu => ConLeche.Level.subst_eq_self (hp u hu)
    induction levels with
    | nil => rfl
    | cons u levels ih =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨he u (by simp), ih (fun v hv => hp v (List.mem_cons_of_mem _ hv)) (fun v hv => he v (by simp [hv]))⟩

/-- The nonpolymorphic fast path is correct for declaration syntax; the local-free condition is the caller's obligation. -/
theorem instantiate_levels_nonpolymorphic_spec {t env locals index x ps args m ks us}
    (hr : ExprReads t env locals index x) (hf : x.hasFvar = false)
    (hm : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      t.scope.meta (UScalar.cast .Usize index) = ok m)
    (hp : m.polymorphic = false) (hc : storedHasLevelParam x = m.polymorphic) :
    term.Terms.instantiate_levels t index ps args = ok (index, t) ∧
      EvalExprReads t env locals index (x.instantiateLevelParams ks us) := by
  refine ⟨instantiate_levels_nonpolymorphic hm hp, ?_⟩
  rw [instantiateLevelParams_nonpolymorphic hf (hc.trans hp)]
  exact .of_reads hr

end Kernel.Proof.Terms
