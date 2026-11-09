import Proof.Nbe.Milestone
import Proof.Nbe.Support
import Proof.Terms.ExprOps

open Aeneas Aeneas.Std
namespace Kernel.Proof.Nbe.OpenSubstitutionObstruction

/-- Unlifted substitution captures an outer function beneath a lambda. -/
theorem captures_outer_function :
    (ConLeche.Expr.lam (.sort .zero) (.app (.bvar 1) (.bvar 0))).instantiate1 (.bvar 0) =
      .lam (.sort .zero) (.app (.bvar 0) (.bvar 0)) := rfl

/-- Capture-avoiding substitution retains the outer function's index beneath the lambda. -/
theorem lifts_outer_function :
    (ConLeche.Expr.lam (.sort .zero) (.app (.bvar 1) (.bvar 0))).instantiate1Lift (.bvar 0) =
      .lam (.sort .zero) (.app (.bvar 1) (.bvar 0)) := rfl

private theorem sort_whnf_eq {W Δ u v} (h : WhnfD W Δ (.sort u) v) : v = .sort u := by
  cases h with
  | whnfRefl => rfl
  | whnfStep step _ => cases step

/-- The self-application introduced by capture has no full inference beneath a Prop binder. -/
theorem captured_application_untypable {W Δ} {σ : CEnv} {b0 app k τ}
    (bound : W.node b0 = some (.Bound 0#u32))
    (application : W.node app = some (.App b0 b0)) :
    ¬ InferD W Δ .full (σ.push (.rigidVar k (.sort Lvl.zero))) app τ := by
  have functionType {T} (h : InferD W Δ .full
      (σ.push (.rigidVar k (.sort Lvl.zero))) b0 T) : T = .sort Lvl.zero := by
    obtain ⟨a, cell, typing⟩ := infer_bound_inv h bound
    simp only [show (0#u32 : U32).val = 0 from rfl, CEnv.cell_push_zero, Option.some.injEq] at cell
    subst a
    rcases typing with typing | ⟨_, _, typing⟩ <;> exact vtype_rigid_inv typing
  intro h
  cases h with
  | appFullUses hn hf hw hp _ _ _ _ _ _ _ =>
    rw [application] at hn; cases hn
    rw [functionType hf] at hw
    cases sort_whnf_eq hw
    exact hp
  | appFullAvoids hn hf hw hp _ _ _ _ _ _ =>
    rw [application] at hn; cases hn
    rw [functionType hf] at hw
    cases sort_whnf_eq hw
    exact hp
  | _ => simp_all

/-- A captured self-application cannot be the body of a fully inferred lambda with Prop domain. -/
theorem captured_lambda_untypable {W Δ σ prop j b0 app lam τ}
    (sort : W.node prop = some (.Sort j)) (zero : W.level j = some Lvl.zero)
    (bound : W.node b0 = some (.Bound 0#u32))
    (application : W.node app = some (.App b0 b0))
    (lambda : W.node lam = some (.Lam prop app)) : ¬ InferD W Δ .full σ lam τ := by
  intro h
  cases h with
  | lamFull hn _ _ evaluated _ _ body _ =>
    rw [lambda] at hn; cases hn
    have value : ∀ {v}, EvalD W Δ σ prop v → v = .sort Lvl.zero := by
      intro v h
      cases h with
      | sort hn hl hv =>
        rw [sort] at hn; cases hn
        rw [zero] at hl; cases hl
        exact hv
      | _ => simp_all
    cases value evaluated
    exact captured_application_untypable bound application body
  | _ => simp_all

/-- The source lambda remains fully inferred while its outer function is captured correctly. -/
theorem source_lambda_typed {W Δ prop j b0 b1 app lam}
    (sort : W.node prop = some (.Sort j)) (zero : W.level j = some Lvl.zero)
    (bound0 : W.node b0 = some (.Bound 0#u32))
    (bound1 : W.node b1 = some (.Bound 1#u32))
    (application : W.node app = some (.App b1 b0))
    (lambda : W.node lam = some (.Lam prop app)) :
    let P := CVal.pi prop (.mk id []) prop
    let f := CVal.rigidVar 0 P
    let captured := CEnv.mk id [some f]
    InferD W Δ .full captured b0 P ∧ EvalD W Δ captured b0 f ∧
      InferD W Δ .full (captured.push f) lam (.lamType (.sort Lvl.zero) (captured.push f) app) := by
  dsimp only
  let P := CVal.pi prop (.mk id []) prop
  let f := CVal.rigidVar 0 P
  let σ := CEnv.mk id [some f]
  have vtyped (k : Nat) (d : CVal) : VTypeD W Δ .full (.rigidVar k d) d :=
    .vNeutral .headRigid .spineNil
  have evaluated (env : CEnv) : EvalD W Δ env prop (.sort Lvl.zero) :=
    .sort sort zero rfl
  have sortTyped : InferD W Δ .full (σ.push f) prop (.sort Lvl.zero.succ) :=
    .inferSort sort zero (by intro _; unfold Ctx.Allows Lvl.under Lvl.zero; simp) rfl
  refine ⟨.inferBound bound0 rfl (vtyped 0 P), .bound bound0 rfl, ?_⟩
  refine Derives.lamFull (k := 1) (bt := .sort Lvl.zero) lambda sortTyped .whnfRefl (evaluated _) ?_ ?_ ?_ (.refl _ _ _)
  · simp [CEnv.Fresh, CEnv.FreshCells, CEnv.push, CEnv.subst, CEnv.cells,
      CVal.rigidVar, CVal.Fresh, CHead.Fresh, CElim.FreshAll]
  · exact True.intro
  · refine Derives.appFullAvoids (dir := true) application
      (.inferBound bound1 rfl (vtyped 0 P)) .whnfRefl (by trivial)
      (.domPi (evaluated _)) (.inferBound bound0 rfl (vtyped 1 (.sort Lvl.zero)))
      (fun _ => .convRefl) (fun h => absurd h (by decide)) ?_ ?_
    · exact Avoids.sort sort
    · exact .instPi (evaluated _)

/-- Fully checking the argument and source body does not make unlifted substitution preserve full inference for an open argument. -/
theorem open_substitution_failure {W Δ prop j b0 b1 sourceApp sourceLam targetApp targetLam}
    (sort : W.node prop = some (.Sort j)) (zero : W.level j = some Lvl.zero)
    (bound0 : W.node b0 = some (.Bound 0#u32))
    (bound1 : W.node b1 = some (.Bound 1#u32))
    (sourceApplication : W.node sourceApp = some (.App b1 b0))
    (sourceLambda : W.node sourceLam = some (.Lam prop sourceApp))
    (targetApplication : W.node targetApp = some (.App b0 b0))
    (targetLambda : W.node targetLam = some (.Lam prop targetApp)) :
    let P := CVal.pi prop (.mk id []) prop
    let f := CVal.rigidVar 0 P
    let captured := CEnv.mk id [some f]
    ∃ bodyType, InferD W Δ .full captured b0 P ∧ EvalD W Δ captured b0 f ∧
      InferD W Δ .full (captured.push f) sourceLam bodyType ∧
      ¬ ∃ resultType, InferD W Δ .full captured targetLam resultType := by
  obtain ⟨argument, value, body⟩ :=
    source_lambda_typed sort zero bound0 bound1 sourceApplication sourceLambda (Δ := Δ)
  exact ⟨_, argument, value, body, fun ⟨_, h⟩ =>
    captured_lambda_untypable sort zero bound0 targetApplication targetLambda h⟩

end Kernel.Proof.Nbe.OpenSubstitutionObstruction
