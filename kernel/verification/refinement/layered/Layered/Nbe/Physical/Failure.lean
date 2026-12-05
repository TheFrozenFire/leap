import Layered.Nbe.Physical.Inv
import Layered.Nbe.TableHas

/-!
# What a refusal carries

An engine refusal is a `Failure`. A pending diagnostic records the engine's diagnostic state when it was raised, a kind holding the values, environments and source terms the message reads, and, for every binder it passed on the way out, the binder's state and domain. `nbe::diagnostic::exception` reads these back: it restores each recorded state and quotes or evaluates the recorded payload there. `FailureOK` is the payload invariant this needs: every recorded value and environment reads in the store, below the depth recorded with it, with an origin the checker's context allows, and every recorded source term satisfies a node predicate `Nd`. Engine growth keeps it.

Inside the engine the node predicate is definedness in the world (`FailureIn`): the engine reads nodes through its view, which `WorldMatches` maps into `W.node`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical

/-- A recorded value reads in the store, below the depth recorded with it, with an allowed origin. -/
def ValAt (G : Ghost) (Δ : Ctx) (R : Rd) (d : U32) (v : nbe.V) : Prop :=
  ∃ a, ReadsVal R v a ∧ a.Below d.val ∧ (G.handles.val v).Allows Δ

/-- A recorded environment reads in the store, below the depth recorded with it, with an allowed origin. -/
def EnvAt (G : Ghost) (Δ : Ctx) (R : Rd) (d : U32) (env : nbe.EnvId) : Prop :=
  ∃ σ, EnvRep R env σ ∧ σ.Below d.val ∧ (G.handles.env env).Allows Δ

/-- The payload of a diagnostic expression. A source term satisfies the node predicate `Nd`. -/
def ExprAt (G : Ghost) (Δ : Ctx) (R : Rd) (Nd : U32 → Prop) (d : U32) : nbe.diagnostic.DiagnosticExpr → Prop
  | .Value v => ValAt G Δ R d v
  | .Source env e => EnvAt G Δ R d env ∧ Nd e
  | .Application f a => ValAt G Δ R d f ∧ ValAt G Δ R d a
  | .Projection v _ _ => ValAt G Δ R d v

/-- The payload of a recorded type: a value, or an environment to evaluate a term in. -/
def TyAt (G : Ghost) (Δ : Ctx) (R : Rd) (d : U32) : nbe.Ty → Prop
  | .Value v => ValAt G Δ R d v
  | .Term env _ => EnvAt G Δ R d env

/-- The payload of a diagnostic kind. A mismatch also records the application term it walks. -/
def KindAt (G : Ghost) (Δ : Ctx) (R : Rd) (Nd : U32 → Prop) (d : U32) : nbe.diagnostic.DiagnosticKind → Prop
  | .Mismatch m => ValAt G Δ R d m.dom ∧ ValAt G Δ R d m.at ∧ TyAt G Δ R d m.fn_type ∧ EnvAt G Δ R d m.env ∧
      Nd m.e
  | .FunExpected x _ => ExprAt G Δ R Nd d x
  | .TypeExpected x => ExprAt G Δ R Nd d x
  | .InvalidProj x _ => ExprAt G Δ R Nd d x
  | .ExprTypeMismatch a b => ValAt G Δ R d a ∧ ValAt G Δ R d b
  | .LetTypeMismatch _ a b => ValAt G Δ R d a ∧ ValAt G Δ R d b
  | .AppTypeMismatch x ty v => ExprAt G Δ R Nd d x ∧ TyAt G Δ R d ty ∧ ValAt G Δ R d v

/-- Every value, environment and source term a failure records reads at the depth recorded with it. -/
def FailureOK (G : Ghost) (Δ : Ctx) (R : Rd) (Nd : U32 → Prop) : nbe.Failure → Prop
  | .Error _ => True
  | .Diagnostic p => KindAt G Δ R Nd p.state.d p.kind ∧ ∀ b ∈ p.binders.val, ValAt G Δ R b.1.d b.2.1

/-- `FailureOK` inside the engine: source terms are nodes of the world. -/
abbrev FailureIn (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) (f : nbe.Failure) : Prop :=
  FailureOK G Δ (EngineRd en) (fun e => (W.node e).isSome) f

/-! ### Engine growth keeps the payload -/

section Mono

variable {G G' : Ghost} {Δ : Ctx} {R R' : Rd} {Nd Nd' : U32 → Prop} {d : U32}

theorem ValAt.mono (hx : StoreExtends R R') (hg : GhostExtends G G' R) {v : nbe.V} :
    ValAt G Δ R d v → ValAt G' Δ R' d v := fun ⟨a, hr, hb, ho⟩ =>
  ⟨a, hr.mono hx, hb, by rw [hg.valOrigin hr]; exact ho⟩

theorem EnvAt.mono (hx : StoreExtends R R') (hg : GhostExtends G G' R) {env : nbe.EnvId} :
    EnvAt G Δ R d env → EnvAt G' Δ R' d env := fun ⟨σ, hr, hb, ho⟩ =>
  ⟨σ, hr.mono hx, hb, by rw [hg.envOrigin hr]; exact ho⟩

theorem ExprAt.mono (hx : StoreExtends R R') (hg : GhostExtends G G' R) (hn : ∀ e, Nd e → Nd' e) :
    ∀ {x : nbe.diagnostic.DiagnosticExpr}, ExprAt G Δ R Nd d x → ExprAt G' Δ R' Nd' d x
  | .Value _, h => ValAt.mono hx hg h
  | .Source _ _, h => ⟨EnvAt.mono hx hg h.1, hn _ h.2⟩
  | .Application _ _, h => ⟨ValAt.mono hx hg h.1, ValAt.mono hx hg h.2⟩
  | .Projection _ _ _, h => ValAt.mono hx hg h

theorem TyAt.mono (hx : StoreExtends R R') (hg : GhostExtends G G' R) :
    ∀ {ty : nbe.Ty}, TyAt G Δ R d ty → TyAt G' Δ R' d ty
  | .Value _, h => ValAt.mono hx hg h
  | .Term _ _, h => EnvAt.mono hx hg h

theorem KindAt.mono (hx : StoreExtends R R') (hg : GhostExtends G G' R) (hn : ∀ e, Nd e → Nd' e) :
    ∀ {k : nbe.diagnostic.DiagnosticKind}, KindAt G Δ R Nd d k → KindAt G' Δ R' Nd' d k
  | .Mismatch _, h => ⟨ValAt.mono hx hg h.1, ValAt.mono hx hg h.2.1, TyAt.mono hx hg h.2.2.1,
      EnvAt.mono hx hg h.2.2.2.1, hn _ h.2.2.2.2⟩
  | .FunExpected _ _, h => ExprAt.mono hx hg hn h
  | .TypeExpected _, h => ExprAt.mono hx hg hn h
  | .InvalidProj _ _, h => ExprAt.mono hx hg hn h
  | .ExprTypeMismatch _ _, h => ⟨ValAt.mono hx hg h.1, ValAt.mono hx hg h.2⟩
  | .LetTypeMismatch _ _ _, h => ⟨ValAt.mono hx hg h.1, ValAt.mono hx hg h.2⟩
  | .AppTypeMismatch _ _ _, h => ⟨ExprAt.mono hx hg hn h.1, TyAt.mono hx hg h.2.1, ValAt.mono hx hg h.2.2⟩

theorem FailureOK.mono (hx : StoreExtends R R') (hg : GhostExtends G G' R) (hn : ∀ e, Nd e → Nd' e) :
    ∀ {f : nbe.Failure}, FailureOK G Δ R Nd f → FailureOK G' Δ R' Nd' f
  | .Error _, _ => trivial
  | .Diagnostic _, h => ⟨KindAt.mono hx hg hn h.1, fun b hb => ValAt.mono hx hg (h.2 b hb)⟩

theorem ValAt.post {W : World} {en en' : nbe.Engine} {v : nbe.V} (hp : EnginePost W G Δ en en' G')
    (h : ValAt G Δ (EngineRd en) en.d v) : ValAt G' Δ (EngineRd en') en'.d v := by
  rw [hp.sameD]; exact ValAt.mono hp.ext hp.ghost h

theorem EnvAt.post {W : World} {en en' : nbe.Engine} {env : nbe.EnvId} (hp : EnginePost W G Δ en en' G')
    (h : EnvAt G Δ (EngineRd en) en.d env) : EnvAt G' Δ (EngineRd en') en'.d env := by
  rw [hp.sameD]; exact EnvAt.mono hp.ext hp.ghost h

theorem TyAt.post {W : World} {en en' : nbe.Engine} {t : nbe.Ty} (hp : EnginePost W G Δ en en' G')
    (h : TyAt G Δ (EngineRd en) en.d t) : TyAt G' Δ (EngineRd en') en'.d t := by
  rw [hp.sameD]; exact TyAt.mono hp.ext hp.ghost h

/-- An engine post-state keeps the payload of every failure raised before it. -/
theorem FailureIn.post {W : World} {en en' : nbe.Engine} {f : nbe.Failure} (hp : EnginePost W G Δ en en' G')
    (h : FailureIn W G Δ en f) : FailureIn W G' Δ en' f :=
  FailureOK.mono hp.ext hp.ghost (fun _ he => he) h

end Mono

/-! ### Raising and propagating a refusal -/

private theorem push_val {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = Result.ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-- A diagnostic raised over a payload that reads at the engine's depth records its payload. -/
theorem diagnostic_failureOK {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {Nd : U32 → Prop}
    {kind : nbe.diagnostic.DiagnosticKind} {f : nbe.Failure} (hk : KindAt G Δ (EngineRd en) Nd en.d kind)
    (h : nbe.diagnostic.Engine.diagnostic en kind = Result.ok f) : FailureOK G Δ (EngineRd en) Nd f := by
  unfold nbe.diagnostic.Engine.diagnostic nbe.diagnostic.Engine.diagnostic_state at h
  simp only [bind_ok] at h
  cases Result.ok_injective h
  exact ⟨hk, fun b hb => by simp [alloc.vec.Vec.new] at hb⟩

/-- Leaving a binder records its state and domain on a pending diagnostic. -/
theorem binder_failure_failureOK {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {Nd : U32 → Prop} {f f' : nbe.Failure}
    {dom : nbe.V} (hf : FailureOK G Δ (EngineRd en) Nd f) (hdom : ValAt G Δ (EngineRd en) en.d dom)
    (h : nbe.diagnostic.Engine.binder_failure en f dom = Result.ok f') : FailureOK G Δ (EngineRd en) Nd f' := by
  unfold nbe.diagnostic.Engine.binder_failure at h
  cases f with
  | Error _ => cases Result.ok_injective h; trivial
  | Diagnostic p =>
    simp only [nbe.diagnostic.Engine.diagnostic_state, bind_ok] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine ⟨hf.1, fun b hb => ?_⟩
    rw [push_val hv] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hf.2 b hb
    · obtain rfl := List.mem_singleton.mp hb
      exact hdom

/-- Naming the binder of the last recorded domain keeps the payload. -/
theorem source_binder_failureOK {G : Ghost} {Δ : Ctx} {R : Rd} {Nd : U32 → Prop} {f f' : nbe.Failure}
    {binder : U32} (hf : FailureOK G Δ R Nd f) (h : nbe.diagnostic.source_binder f binder = Result.ok f') :
    FailureOK G Δ R Nd f' := by
  unfold nbe.diagnostic.source_binder at h
  cases f with
  | Error _ => cases Result.ok_injective h; trivial
  | Diagnostic p =>
    simp only at h
    split at h
    · obtain ⟨i, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨⟨ds, v, o⟩, back⟩, hidx, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hold : (ds, v, o) ∈ p.binders.val := List.mem_of_getElem? (vec_index_mut_val hidx).1
      refine ⟨hf.1, fun b hb => ?_⟩
      rcases vec_index_mut_mem hidx _ b hb with rfl | hb
      · exact hf.2 (ds, v, o) hold
      · exact hf.2 b hb
    · cases Result.ok_injective h
      exact hf

/-- Leaving a binder on a refusal (`under`): the refusal of the body, read in the engine `under` returns, gains the
binder's state at the restored depth and its domain. -/
theorem FailureIn.under_exit {W : World} {G : Ghost} {Δ : Ctx} {en' en2 : nbe.Engine} {f0 f : nbe.Failure}
    {dom : nbe.V} (hRd : EngineRd en' = EngineRd en2) (hf0 : FailureIn W G Δ en2 f0)
    (hdom : ValAt G Δ (EngineRd en') en'.d dom)
    (h : nbe.diagnostic.Engine.binder_failure en' f0 dom = Result.ok f) : FailureIn W G Δ en' f :=
  binder_failure_failureOK (by rw [hRd]; exact hf0) hdom h

/-- A refusal over a source term the engine read (`infer_compound` on a projection it cannot type, `nbe.rs`): the
environment is the call's, read at the call's depth, and the term is a node of the world. -/
theorem source_failureIn {W : World} {G G1 : Ghost} {Δ : Ctx} {en en1 : nbe.Engine} {vw : nbe.View}
    {env1 : nbe.EnvId} {e : U32} {σ : CEnv} {n : expr_ast.Node} {msg : error_ast.Error error.Diagnostic}
    {f : nbe.Failure} (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hb : σ.Below en.d.val)
    (ha : (G.handles.env env1).Allows Δ) (hvw : nbe.Engine.view en = Result.ok vw)
    (hn : nbe.View.node vw e = Result.ok n) (hp : EnginePost W G Δ en en1 G1)
    (h : nbe.diagnostic.Engine.diagnostic en1 (.InvalidProj (.Source env1 e) msg) = Result.ok f) :
    FailureIn W G1 Δ en1 f := by
  refine diagnostic_failureOK ?_ h
  simp only [KindAt, ExprAt]
  exact ⟨EnvAt.mono hp.ext hp.ghost (by rw [hp.sameD]; exact ⟨σ, hrep, hb, ha⟩),
    by rw [hinv.world.node vw e n hvw hn]; rfl⟩

end Layered.Nbe.Physical
