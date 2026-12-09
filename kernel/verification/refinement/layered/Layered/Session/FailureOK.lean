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
    (hinv : Inv W G Δ en) : Inv W G Δ (ctl st en) := by
  sorry

theorem OuterOK.atState {rows : U32 → Option env.Decl} {en : nbe.Engine} (st : nbe.diagnostic.DiagnosticState)
    (ho : OuterOK rows en) : OuterOK rows (ctl st en) := by
  sorry

theorem QuotePost.atState {rows : U32 → Option env.Decl} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    (st : nbe.diagnostic.DiagnosticState) (h : QuotePost rows G Δ en en' G') :
    QuotePost rows G Δ (ctl st en) (ctl st en') G' := by
  sorry

/-- `ty_value` (`TyValueSpec`) in a world, with the receipt on refusal. -/
theorem ty_value_receipt {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {t : nbe.Ty} {tc : TyCode}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hr : TyRep (EngineRd en) t tc) (hb : tc.Below en.d.val)
    (ha : tyAllows G.handles Δ t) (h : nbe.Engine.ty_value en t = Result.ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      (∀ v, r = .Ok v → ∃ b, ReadsVal (EngineRd en') v b ∧ ScopedBy (fun k => tc.Below k) b ∧
        UsableBy (tyOrigin W Δ G.handles t) (G'.handles.val v)) ∧
      ∀ f, r = .Err f → FailureIn W G' Δ en' f := by
  sorry

end Layered.Session
