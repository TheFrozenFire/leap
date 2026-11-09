import Proof.Nbe.Milestone
import Proof.Nbe.Support
import Proof.Inductive.LocalRenamingSupport

open Aeneas Aeneas.Std
namespace Kernel.Proof.Nbe.AmbientAbstractionObstruction

/-- The proposition local that a lambda will abstract. -/
def proposition : LocalCode := ⟨0, .sort Lvl.zero, none⟩

/-- An ambient hypothesis whose type depends on the local being abstracted. -/
def hypothesis : LocalCode := ⟨1, proposition.code 0, none⟩

private theorem no_step_rigid {W Δ k ty es r} :
    ¬ Derives W Δ (.step (.neutral (.rigid k ty) es) r) := by intro h; cases h

private theorem no_step_local {W Δ id index ty es r} :
    ¬ Derives W Δ (.step (.neutral (.loc id index ty none) es) r) := by intro h; cases h

private theorem sort_whnf_eq {W Δ u v} (h : WhnfD W Δ (.sort u) v) : v = .sort u := by
  cases h with
  | whnfRefl => rfl
  | whnfStep step _ => cases step

private theorem not_prop_sort {W Δ u} : ¬ Derives W Δ (.isProp (.sort u) true) := by
  intro h
  cases h with
  | propPi hw hp _ _ _ _ _ => cases sort_whnf_eq hw; exact hp
  | propYes hw _ _ _ => cases sort_whnf_eq hw

private def Distinct (k : Nat) : Form → Prop
  | .conv x y | .cong x y =>
    x = .rigidVar k (.sort Lvl.zero) → y = proposition.code 0 → False
  | _ => True

private theorem distinct {W Δ f k} (h : Derives W Δ f) : Distinct k f := by
  induction h
  all_goals simp only [Distinct, proposition, LocalCode.code, CVal.rigidVar] at *
  all_goals try trivial
  all_goals try (intro hx hy; cases hx; cases hy)
  all_goals try solve | simp_all [SameClosure, SameHead, natPred, NatZero, IsPi]
  all_goals try solve | exact (no_step_rigid (by assumption)).elim
  all_goals try solve | exact (no_step_local (by assumption)).elim
  all_goals try solve | cases (show Derives W _ (.etaConv _ _) from by assumption)
  case convProof =>
    have eq := vtype_rigid_inv (k := k) (ty := .sort Lvl.zero) (by assumption)
    apply not_prop_sort
    rwa [← eq]
  case convUnit =>
    have eq := vtype_rigid_inv (k := k) (ty := .sort Lvl.zero) (by assumption)
    have hw := sort_whnf_eq (by rwa [← eq])
    cases hw

/-- A fresh proposition variable cannot convert to a different fixed proposition local. -/
theorem no_conversion {W Δ k} : ¬ ConvD W Δ (.rigidVar k (.sort Lvl.zero)) (proposition.code 0) :=
  fun h => distinct h rfl rfl

private theorem local_type {W Δ g id index ty τ}
    (h : VTypeD W Δ g (.neutral (.loc id index ty none) []) τ) : τ = ty := by
  cases h with
  | vNeutral head spine => cases head; cases spine; rfl
  | vPiIO pi _ => cases pi

private def DistinctRev (k : Nat) : Form → Prop
  | .conv x y | .cong x y =>
    x = proposition.code 0 → y = .rigidVar k (.sort Lvl.zero) → False
  | _ => True

private theorem distinctRev {W Δ f k} (h : Derives W Δ f) : DistinctRev k f := by
  induction h
  all_goals simp only [DistinctRev, proposition, LocalCode.code, CVal.rigidVar] at *
  all_goals try trivial
  all_goals try (intro hx hy; cases hx; cases hy)
  all_goals try solve | simp_all [SameClosure, SameHead, natPred, NatZero, IsPi]
  all_goals try solve | exact (no_step_rigid (by assumption)).elim
  all_goals try solve | exact (no_step_local (by assumption)).elim
  all_goals try solve | cases (show Derives W _ (.etaConv _ _) from by assumption)
  case convProof =>
    have eq := local_type (by assumption)
    apply not_prop_sort
    rwa [← eq]
  case convUnit =>
    have eq := local_type (by assumption)
    have hw := sort_whnf_eq (by rwa [← eq])
    cases hw

/-- Nor the fixed proposition local to the fresh variable. -/
theorem no_conversion_rev {W Δ k} : ¬ ConvD W Δ (proposition.code 0) (.rigidVar k (.sort Lvl.zero)) :=
  fun h => distinctRev h rfl rfl

/-- The let body is fully checked while its annotation and ambient value use the same proposition local. -/
theorem source_let_typed {W Δ prop j a y body}
    (sort : W.node prop = some (.Sort j)) (zero : W.level j = some Lvl.zero)
    (aNode : W.node a = some (.Free 0#u32)) (aLocal : Δ.locals 0 = some proposition)
    (yNode : W.node y = some (.Free 1#u32)) (yLocal : Δ.locals 1 = some hypothesis)
    (bodyNode : W.node body = some (.Let a y prop)) :
    InferD W Δ .full (.mk id []) body (.sort Lvl.zero.succ) := by
  have aTyped : InferD W Δ .full (.mk id []) a (.sort Lvl.zero) :=
    .inferFree aNode aLocal (.vNeutral .headLoc .spineNil)
  have yTyped : InferD W Δ .full (.mk id []) y (proposition.code 0) :=
    .inferFree yNode yLocal (.vNeutral .headLoc .spineNil)
  refine .letFull (dir := true) bodyNode aTyped .whnfRefl yTyped (.free aNode aLocal) (fun _ => .convRefl)
    (fun h => absurd h (by decide)) (.free yNode yLocal) ?_
  exact .inferSort sort zero (by intro _; unfold Ctx.Allows Lvl.under Lvl.zero; simp) rfl

/-- Abstracting the proposition while retaining its dependent ambient value makes the let annotation fail conversion, in either orientation. -/
theorem abstracted_let_untypable {W Δ} {σ : CEnv} {prop b0 y body k τ}
    (bound : W.node b0 = some (.Bound 0#u32))
    (yNode : W.node y = some (.Free 1#u32)) (yLocal : Δ.locals 1 = some hypothesis)
    (bodyNode : W.node body = some (.Let b0 y prop)) :
    ¬ InferD W Δ .full (σ.push (.rigidVar k (.sort Lvl.zero))) body τ := by
  intro h
  cases h with
  | @letFull _ _ _ _ _ _ _ _ _ _ dir _ _ hn _ _ inferred evaluated conversion conversion' _ _ =>
    rw [bodyNode] at hn; cases hn
    have annotation : ∀ {v}, EvalD W Δ (σ.push (.rigidVar k (.sort Lvl.zero))) b0 v →
        v = .rigidVar k (.sort Lvl.zero) := by
      intro v h
      cases h with
      | bound hn hc => rw [bound] at hn; cases hn; exact Option.some.inj hc.symm
      | _ => simp_all
    have valueType : ∀ {t}, InferD W Δ .full (σ.push (.rigidVar k (.sort Lvl.zero))) y t →
        t = proposition.code 0 := by
      intro t h
      cases h with
      | inferFree hn hl hv =>
        rw [yNode] at hn; cases hn
        change Δ.locals 1 = some _ at hl
        rw [yLocal] at hl; cases hl
        exact local_type hv
      | _ => simp_all
    cases annotation evaluated
    cases valueType inferred
    cases dir
    · exact no_conversion_rev (conversion' rfl)
    · exact no_conversion (conversion rfl)
  | _ => simp_all

/-- Closing a local while retaining an ambient hypothesis of its type cannot fully infer the resulting lambda. -/
theorem abstracted_lambda_untypable {W Δ σ prop j b0 y body closed τ}
    (sort : W.node prop = some (.Sort j)) (zero : W.level j = some Lvl.zero)
    (bound : W.node b0 = some (.Bound 0#u32))
    (yNode : W.node y = some (.Free 1#u32)) (yLocal : Δ.locals 1 = some hypothesis)
    (bodyNode : W.node body = some (.Let b0 y prop))
    (closedNode : W.node closed = some (.Lam prop body)) :
    ¬ InferD W Δ .full σ closed τ := by
  intro h
  cases h with
  | lamFull hn _ _ evaluated _ _ body _ =>
    rw [closedNode] at hn; cases hn
    have domain : ∀ {v}, EvalD W Δ σ prop v → v = .sort Lvl.zero := by
      intro v h
      cases h with
      | sort hn hl hv =>
        rw [sort] at hn; cases hn
        rw [zero] at hl; cases hl
        exact hv
      | _ => simp_all
    cases domain evaluated
    exact abstracted_let_untypable bound yNode yLocal bodyNode body
  | _ => simp_all

/-- Abstraction replaces the selected local but retains the dependent ambient local and its annotation. -/
theorem retains_dependent_ambient :
    (ConLeche.Expr.letE (.fvar 0 (.sort .zero))
      (.fvar 1 (.fvar 0 (.sort .zero))) (.sort .zero)).abstract1 0 0 =
    .letE (.bvar 0) (.fvar 1 (.fvar 0 (.sort .zero))) (.sort .zero) := rfl

/-- Support and distinctness alone permit an ambient local to depend on the local being closed. -/
theorem dependency_satisfies_support :
    Inductive.LocalSupport [1, 0]
      (.letE (.fvar 0 (.sort .zero)) (.fvar 1 (.fvar 0 (.sort .zero))) (.sort .zero)) ∧
    Inductive.LocalSupport [1] (.sort .zero) ∧ ([1] ++ [0] : List Nat).Nodup := by
  simp [Inductive.LocalSupport]

/-- Single-local closure preserves the dependent ambient local's annotation. -/
theorem dependent_ambient_closure :
    Inductive.bindLambda [⟨0, .sort .zero⟩]
      (.letE (.fvar 0 (.sort .zero)) (.fvar 1 (.fvar 0 (.sort .zero))) (.sort .zero)) =
    .lam (.sort .zero) (.letE (.bvar 0) (.fvar 1 (.fvar 0 (.sort .zero))) (.sort .zero)) := rfl

end Kernel.Proof.Nbe.AmbientAbstractionObstruction
