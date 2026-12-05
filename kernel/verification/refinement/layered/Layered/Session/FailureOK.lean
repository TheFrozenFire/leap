import Layered.Session.CheckerRun
import Layered.Check.QuoteInv
import Layered.Check.IntoDecl
import Layered.Nbe.Physical.Failure

/-!
# Reading a refusal back

`nbe::diagnostic::exception` reads a pending diagnostic back (`Nbe/Physical/Failure.lean` describes what it records): it restores each recorded state and quotes or evaluates the recorded payload there. Against the engine's terms a source term is a cell of the node arena (`FailureAt`); a refusal raised inside the engine names nodes of its world, which are such cells (`FailureIn.arena`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Terms Layered.Check Layered.Nbe
open Layered.Nbe.Physical

namespace Layered.Session

/-- `FailureOK` against an engine's terms: source terms are cells of its node arena. -/
abbrev FailureAt (G : Ghost) (Δ : Ctx) (en : nbe.Engine) (f : nbe.Failure) : Prop :=
  FailureOK G Δ (EngineRd en) (fun e => e.val < Leap.EndStatement.arenaLen en.t.scope.nodes) f

/-- A refusal from inside the engine reads back against the engine's terms: a node of the engine's world is a
cell of its node arena. -/
theorem FailureIn.arena {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {f : nbe.Failure}
    (ho : OuterOK rows en) (h : FailureIn (engineWorld en) G Δ en f) : FailureAt G Δ en f :=
  FailureOK.mono (.refl _) (.refl _ _) (fun e he => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp he
    exact arenaCell_some_lt ho.store.terms.nodesWF hx) h

/-- An engine post-state keeps the payload of every failure raised before it. -/
theorem FailureAt.post {W : World} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {f : nbe.Failure}
    (hp : EnginePost W G Δ en en' G') (h : FailureAt G Δ en f) : FailureAt G' Δ en' f :=
  FailureOK.mono hp.ext hp.ghost (fun _ he => by rw [hp.sameT]; exact he) h

/-- A quoting step keeps the payload of every failure raised before it. -/
theorem FailureAt.quote {rows : U32 → Option env.Decl} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {f : nbe.Failure} (hp : QuotePost rows G Δ en en' G') (ho : OuterOK rows en) (h : FailureAt G Δ en f) :
    FailureAt G' Δ en' f :=
  FailureOK.mono hp.ext hp.ghost (fun _ he => hp.lt ho he) h

/-! ### Reading a refusal back -/

/-- The diagnostic state of an engine. -/
def stateOf (en : nbe.Engine) : nbe.diagnostic.DiagnosticState :=
  { d := en.d, depth := en.depth, eager := en.eager, probe := en.probe, aborted := en.aborted }

/-- An engine at a recorded diagnostic state. -/
def ctl (st : nbe.diagnostic.DiagnosticState) (en : nbe.Engine) : nbe.Engine :=
  { en with eager := st.eager, d := st.d, depth := st.depth, probe := st.probe, aborted := st.aborted }

theorem ctl_ctl (s s' : nbe.diagnostic.DiagnosticState) (en : nbe.Engine) : ctl s (ctl s' en) = ctl s en := rfl

theorem ctl_stateOf (en : nbe.Engine) : ctl (stateOf en) en = en := rfl

theorem restore_eq {en en' : nbe.Engine} {st : nbe.diagnostic.DiagnosticState}
    (h : nbe.diagnostic.Engine.restore_diagnostic_state en st = Result.ok en') : en' = ctl st en := by
  unfold nbe.diagnostic.Engine.restore_diagnostic_state at h
  exact (Result.ok_injective h).symm

theorem state_eq {en : nbe.Engine} {st : nbe.diagnostic.DiagnosticState}
    (h : nbe.diagnostic.Engine.diagnostic_state en = Result.ok st) : st = stateOf en := by
  unfold nbe.diagnostic.Engine.diagnostic_state at h
  exact (Result.ok_injective h).symm

theorem Inv.atState {W : World} {G : Ghost} {Δ : Ctx} {en : nbe.Engine} (st : nbe.diagnostic.DiagnosticState)
    (hinv : Inv W G Δ en) : Inv W G Δ (ctl st en) :=
  have hx : StoreExtends (EngineRd en) (EngineRd (ctl st en)) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl
    levels := hinv.levels
    clearable := hinv.clearable
    localEvalClearable := hinv.localEvalClearable
    cache := hinv.cache
    valsRead := hinv.valsRead
    envsRead := hinv.envsRead
    envOrigin := hinv.envOrigin
    valsClass := hinv.valsClass
    closureOrigin := hinv.closureOrigin
    neuOrigin := hinv.neuOrigin
    localHead := hinv.localHead
    frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
    localEval := hinv.localEval
    trialEvals := hinv.trialEvals
    spinesPos := hinv.spinesPos
    extra := hinv.extra.mono hx (.refl _ _) }

theorem OuterOK.atState {rows : U32 → Option env.Decl} {en : nbe.Engine} (st : nbe.diagnostic.DiagnosticState)
    (ho : OuterOK rows en) : OuterOK rows (ctl st en) :=
  ⟨ho.store, ho.levels, ho.inst, ho.nodes, ho.metas, ho.env, ho.known, ho.nat⟩

theorem QuotePost.atState {rows : U32 → Option env.Decl} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    (st : nbe.diagnostic.DiagnosticState) (h : QuotePost rows G Δ en en' G') :
    QuotePost rows G Δ (ctl st en) (ctl st en') G' :=
  ⟨Inv.atState st h.inv, OuterOK.atState st h.outer, h.ext, h.ghost, h.xN, h.xL, h.env, h.context, h.known, h.locals,
    rfl, h.wx, h.meta, h.generation, h.native, h.verdictKnown⟩

/-- What reading a pending diagnostic back uses of the engine: quoting a value, and evaluating a recorded type. Each
is its contract with the receipt on refusal: `quote` as `QuoteSpec` states it, and `ty_value` as `TyValueSpec` does
in the engine's world. -/
structure ReadbackSpecs (rows : U32 → Option env.Decl) : Prop where
  quote : ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Failure},
    Inv (engineWorld en) G Δ en → OuterOK rows en → ReadsVal (EngineRd en) v a → a.Below en.d.val →
    (G.handles.val v).Allows Δ → nbe.Engine.quote en v = Result.ok (r, en') →
    ∃ G', QuotePost rows G Δ en en' G' ∧ QuoteOut r en' ∧ QuoteClean en' G' Δ (fun W S F => CleanVal W S F a) r ∧
      ∀ f, r = .Err f → FailureAt G' Δ en' f
  tyValue : ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {t : nbe.Ty} {tc : TyCode}
    {r : core.result.Result nbe.V nbe.Failure},
    Inv (engineWorld en) G Δ en → TyRep (EngineRd en) t tc → tc.Below en.d.val → tyAllows G.handles Δ t →
    nbe.Engine.ty_value en t = Result.ok (r, en') →
    ∃ G', EnginePost (engineWorld en) G Δ en en' G' ∧
      (∀ v, r = .Ok v → ∃ b, ReadsVal (EngineRd en') v b ∧ ScopedBy (fun k => tc.Below k) b ∧
        UsableBy (tyOrigin (engineWorld en) Δ G.handles t) (G'.handles.val v)) ∧
      ∀ f, r = .Err f → FailureIn (engineWorld en) G' Δ en' f

end Layered.Session
