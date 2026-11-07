import Proof.Nbe.Lookup

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint Lean.Order

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-! ## The evaluator's store invariant -/

/-- The engine's term view is the world's frozen term storage. -/
def TermsMatch (W : World) (self : nbe.Engine) : Prop :=
  ∀ view e n, nbe.Engine.view self = ok view → nbe.View.node view e = ok n → W.node e = some n

/-- Every evaluation memo entry is keyed by an environment and a term, and its
value reads as the term's evaluation under that environment in frame `Δ`. -/
def EvalMemoOK (W : World) (Δ : Ctx) (R : Rd) : Prop :=
  ∀ (k : Std.U64) (v : nbe.V), TableHas R.s.eval k v →
    ∃ (env : nbe.EnvId) (e : Std.U32) (σ : CEnv) (a : CVal), k.val = env.val * 2 ^ 32 + e.val ∧
      EnvRep R env σ ∧ ReadsVal R v a ∧ EvalD W Δ σ e a

/-- What evaluation keeps true of an engine checking in frame `Δ`: its frame,
its term view, the extension table, the binder-domain memo and the evaluation memo. -/
structure EvalInv (W : World) (Δ : Ctx) (names : verified_arena.Arena env.NameKey)
    (en : nbe.Engine) : Prop where
  frame : EngineFrame en Δ
  terms : TermsMatch W en
  extended : ExtendedOK (Rd.ofEngine names en)
  dom : DomCacheOK W Δ (Rd.ofEngine names en)
  memo : EvalMemoOK W Δ (Rd.ofEngine names en)

/-! ## Evaluation contracts -/

/-- What an evaluator call returning `out` establishes, on Rust error as on
success: the invariant and append-only growth; a returned value moreover reads
as an evaluation of the term under `σ`. -/
def EvalPost (W : World) (Δ : Ctx) (names : verified_arena.Arena env.NameKey) (self : nbe.Engine)
    (σ : CEnv) (e : Std.U32) (out : core.result.Result nbe.V error_ast.Error × nbe.Engine) : Prop :=
  EvalInv W Δ names out.2 ∧ StoreExtends (Rd.ofEngine names self) (Rd.ofEngine names out.2) ∧
    ∀ v, out.1 = .Ok v → ∃ a, ReadsVal (Rd.ofEngine names out.2) v a ∧ EvalD W Δ σ e a

/-- The contract of an evaluator entry point `f`: from an engine satisfying the
invariant and an environment reading as `σ`. -/
def EvalContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → nbe.EnvId → Std.U32 →
      Result (core.result.Result nbe.V error_ast.Error × nbe.Engine)) : Prop :=
  ∀ (self : nbe.Engine) env e out, f self env e = ok out →
    ∀ Δ σ, EvalInv W Δ names self → EnvRep (Rd.ofEngine names self) env σ →
      EvalPost W Δ names self σ e out

/-- The evaluator's part of the simultaneous specification of the shared fixed
point: `eval` and the two entry points it dispatches to. -/
def EvaluatorSpec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop :=
  EvalContract W names (Proof.Core.eval fs) ∧ EvalContract W names (Proof.Core.eval_leaf fs) ∧
    EvalContract W names (Proof.Core.eval_memo fs)

theorem evaluatorSpec_admissible (W : World) (names : verified_arena.Arena env.NameKey) :
    admissible (EvaluatorSpec W names) := by
  apply admissible_and
  · apply Proof.Core.eval.admissible (EvalContract W names)
    unfold EvalContract
    admissible_ok_imp
  · apply admissible_and
    · apply Proof.Core.eval_leaf.admissible (EvalContract W names)
      unfold EvalContract
      admissible_ok_imp
    · apply Proof.Core.eval_memo.admissible (EvalContract W names)
      unfold EvalContract
      admissible_ok_imp

/-! ## The body of `eval` -/

/-- The generated `eval` meets its contract, given the contracts of the entry
points it dispatches compound and leaf terms to. A bound variable evaluates to
its captured cell. -/
theorem eval_body (W : World) (names : verified_arena.Arena env.NameKey) (fs : Proof.Core.Functions)
    (ih : EvaluatorSpec W names fs) : EvalContract W names (Proof.Core.eval (Proof.Core.body fs)) := by
  intro self env e out h Δ σ hinv henv
  dsimp only [Proof.Core.eval, Proof.Core.body] at h
  obtain ⟨view, hview, h⟩ := bind_eq_ok h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  have hW := hinv.terms view e n hview hn
  cases Result.ok_injective hview
  split at h
  · rename_i i
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine ⟨hinv, StoreExtends.refl _, fun v hv => ?_⟩
    subst hv
    obtain ⟨a, hc, ha⟩ := lookup_spec (names := names) hr henv
    exact ⟨a, ha, .bound hW hc⟩
  all_goals first
    | exact ih.2.2 self env e out h Δ σ hinv henv
    | exact ih.2.1 self env e out h Δ σ hinv henv

end Kernel.Proof.Nbe
