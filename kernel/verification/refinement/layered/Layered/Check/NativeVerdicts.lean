import Layered.Check.EngineWorld
import Layered.Nbe.Physical.InvBatchC1

/-! # Provenance of the native verifier's positive cache entries -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe.Physical
open Lean.Order

namespace Layered.Check

private theorem cells_of_values {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α}
    (ha : InMemoryArenaWF a) (hb : InMemoryArenaWF b) (h : arenaVals a = arenaVals b) :
    arenaCell a = arenaCell b := by
  sorry

private theorem env_at_cells {t t' : term.Terms} {ev ctx rows}
    (he : EnvOK t ev ctx rows) (hn : termCell t'.scope = termCell t.scope)
    (hl : arenaLen t'.u.levels = arenaLen t.u.levels) : EnvOK t' ev ctx rows :=
  { he with
    tyClosed := by simpa only [TermClosed, hn] using he.tyClosed
    valueClosed := by simpa only [TermClosed, hn] using he.valueClosed
    rhsClosed := by simpa only [TermClosed, hn] using he.rhsClosed
    resLevel := by simpa only [hl] using he.resLevel }

theorem NativeMatch.of_equal_cells {t t' : term.Terms} {ev ctx n}
    (hn : termCell t'.scope = termCell t.scope)
    (hl : arenaCell t'.u.levels = arenaCell t.u.levels)
    (h : NativeMatch t ev ctx n) : NativeMatch t' ev ctx n := by
  sorry

private theorem authorization_cells (vf : VerifierFrame) {t ev ctx rows kn vs n b t' vs'}
    (hs : StoreOK t.u.levels t.scope) (hl : LevelArenaWF t.u.levels) (hi : InstOK t)
    (he : EnvOK t ev ctx rows) (hk : nbe.Known.new ev ctx = Result.ok kn)
    (hr : KnownResolutions ev ctx kn) (hc : DeclsClosed t ev) (hv : VerdictsOK t ev ctx vs)
    (ha : native.authorized t ev ctx vs n = Result.ok (b, t', vs')) :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
    EnvOK t' ev ctx rows ∧ DeclsClosed t' ev ∧
    termCell t'.scope = termCell t.scope ∧ arenaCell t'.u.levels = arenaCell t.u.levels ∧
    TermArenasEq t'.scope t.scope ∧ PackingKeep t t' := by
  sorry

/-- An approximation that returns a value agrees with the fixed point at that call. -/
private theorem returned_of_le {α : Type} {x y : Result α} {out : α}
    (h : x ⊑ y) (hx : x = Result.ok out) : y = Result.ok out := by
  sorry

private theorem induct_below {α : Type} [CCPO α] {f : α → α} {hf : monotone f}
    (P : α → Prop) (hadm : admissible P)
    (step : ∀ x, x ⊑ fix f hf → P x → P (f x)) : P (fix f hf) := by
  refine (fix_induct hf (fun x => x ⊑ fix f hf ∧ P x)
    (admissible_and _ _ (fun _ hc hs => csup_le hc hs) hadm) ?_).2
  intro x hx
  exact ⟨(fix_eq hf).symm ▸ hf _ _ hx.1, step x hx.1 hx.2⟩

private abbrev VerdictReturn := Bool × term.Terms × NativeVerdicts
private abbrev LoopReturn := Sum (term.Terms × NativeVerdicts) VerdictReturn
private abbrev VerdictCall := term.Terms → NativeVerdicts → U32 → Result VerdictReturn
private abbrev LoopCall := term.Terms → NativeVerdicts → U32 → native.Op → native.Closure →
  Slice native.Op → Usize → Result LoopReturn
private abbrev Calls := VerdictCall ×' VerdictCall ×' LoopCall

noncomputable local instance : CCPO VerdictCall := by
  repeat first | refine @instCCPOPi _ _ (fun _ => ?_) | exact inferInstance

noncomputable local instance : CCPO LoopCall := by
  repeat first | refine @instCCPOPi _ _ (fun _ => ?_) | exact inferInstance

private def loopVerdicts : LoopReturn → NativeVerdicts
  | .inl (_, vs) | .inr (_, _, vs) => vs

private abbrev AtEntry (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (rows : U32 → Option env.Decl) (vs : NativeVerdicts) (p : Prop) : Prop :=
  StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t → EnvOK t ev ctx rows →
  DeclsClosed t ev → VerdictsOK t ev ctx vs → p

private def AuthSpec (ev : env.Environment) (ctx : synthetic.Context) (rows : U32 → Option env.Decl) (f : VerdictCall) : Prop :=
  ∀ t vs n b t' vs', f t vs n = Result.ok (b, t', vs') →
    AtEntry t ev ctx rows vs (VerdictsOK t ev ctx vs' ∧ (b = true → NativeMatch t ev ctx n))

private def VerifySpec (ev : env.Environment) (ctx : synthetic.Context) (rows : U32 → Option env.Decl) (f : VerdictCall) : Prop :=
  ∀ t vs n b t' vs', f t vs n = Result.ok (b, t', vs') → AtEntry t ev ctx rows vs (VerdictsOK t ev ctx vs')

private def LoopSpec (ev : env.Environment) (ctx : synthetic.Context) (rows : U32 → Option env.Decl) (f : LoopCall) : Prop :=
  ∀ t vs n op closure deps i out, f t vs n op closure deps i = Result.ok out →
    AtEntry t ev ctx rows vs (VerdictsOK t ev ctx (loopVerdicts out))

private def VerdictSpecs (ev : env.Environment) (ctx : synthetic.Context) (rows : U32 → Option env.Decl) (fs : Calls) : Prop :=
  AuthSpec ev ctx rows fs.1 ∧ VerifySpec ev ctx rows fs.2.1 ∧ LoopSpec ev ctx rows fs.2.2

private theorem verdictSpecs_admissible (ev : env.Environment) (ctx : synthetic.Context) (rows : U32 → Option env.Decl) :
    @admissible Calls inferInstance (VerdictSpecs ev ctx rows) :=
  admissible_and _ _ (admissible_pprod_fst (AuthSpec ev ctx rows) (by unfold AuthSpec; admissible_call_eq_ok))
    (admissible_pprod_snd _ (admissible_and _ _
      (admissible_pprod_fst (VerifySpec ev ctx rows) (by unfold VerifySpec; admissible_call_eq_ok))
      (admissible_pprod_snd (LoopSpec ev ctx rows) (by unfold LoopSpec; admissible_call_eq_ok))))

private theorem verifier_receipts (vf : VerifierFrame) {ev ctx kn}
    (rows : U32 → Option env.Decl) (hk : nbe.Known.new ev ctx = Result.ok kn) (hr : KnownResolutions ev ctx kn) :
    VerdictSpecs ev ctx rows (native.authorized.mutual ev ctx) := by
  sorry

/-- Each positive cache entry after authorization, including a recursively verified dependency,
has a receipt at the returned terms. -/
theorem authorized_verdicts (vf : VerifierFrame) {t ev ctx rows kn vs n b t' vs'}
    (hs : StoreOK t.u.levels t.scope) (hl : LevelArenaWF t.u.levels) (hi : InstOK t)
    (he : EnvOK t ev ctx rows) (hk : nbe.Known.new ev ctx = Result.ok kn)
    (hr : KnownResolutions ev ctx kn) (hc : DeclsClosed t ev) (hv : VerdictsOK t ev ctx vs)
    (ha : native.authorized t ev ctx vs n = Result.ok (b, t', vs')) :
    VerdictsOK t' ev ctx vs' ∧ (b = true → NativeMatch t' ev ctx n) := by
  sorry

/-- Recording a slice of operations preserves receipts for the map and all its new positive entries, the metadata
arena's values and the store's packing. -/
theorem record_frame_verdicts (vf : VerifierFrame) {t ev ctx rows kn vs t' vs' operations}
    (hs : StoreOK t.u.levels t.scope) (hl : LevelArenaWF t.u.levels) (hi : InstOK t)
    (he : EnvOK t ev ctx rows) (hk : nbe.Known.new ev ctx = Result.ok kn)
    (hr : KnownResolutions ev ctx kn) (hc : DeclsClosed t ev) (hv : VerdictsOK t ev ctx vs)
    (h : native.record t ev ctx vs operations = Result.ok (t', vs')) : StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      EnvOK t' ev ctx rows ∧ termCell t'.scope = termCell t.scope ∧
      arenaCell t'.u.levels = arenaCell t.u.levels ∧ VerdictsOK t' ev ctx vs' ∧
      TermArenasEq t'.scope t.scope ∧ PackingKeep t t' := by
  sorry

/-- Every positive entry after recording has a receipt at the returned terms. -/
theorem record_verdicts (vf : VerifierFrame) {t ev ctx rows kn vs t' vs' operations}
    (hs : StoreOK t.u.levels t.scope) (hl : LevelArenaWF t.u.levels) (hi : InstOK t)
    (he : EnvOK t ev ctx rows) (hk : nbe.Known.new ev ctx = Result.ok kn)
    (hr : KnownResolutions ev ctx kn) (hc : DeclsClosed t ev) (hv : VerdictsOK t ev ctx vs)
    (h : native.record t ev ctx vs operations = Result.ok (t', vs')) : VerdictsOK t' ev ctx vs' := by
  sorry

end Layered.Check
