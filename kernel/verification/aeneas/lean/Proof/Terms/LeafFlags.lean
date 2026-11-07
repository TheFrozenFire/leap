import Proof.Terms.ConstructionWF
import Proof.Levels.ScopeComplete

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint
open Kernel.Proof.Levels (NamesInjective LevelArenaWF ParamsRead)

namespace Kernel.Proof.Terms

private theorem defined_empty (u : ConLeche.Level) :
    u.allParamsDefined [] = !u.hasParam := by
  induction u <;> simp_all [ConLeche.Level.allParamsDefined, ConLeche.Level.hasParam]

/-- The empty-parameter scope check is exactly absence of universe parameters. -/
theorem allowed_empty_spec {names source index u params answer}
    (hi : NamesInjective names) (hw : LevelArenaWF names source)
    (hr : LevelReads names source index u) (hp : params.val = [])
    (h : verified_level_scope.allowed source index params = ok answer) : answer = !u.hasParam := by
  have hs := Kernel.Proof.Levels.allowed_complete hi hw hr
    (show ParamsRead names params.val [] by rw [hp]; exact .nil) h
  rw [defined_empty] at hs
  cases answer <;> cases hu : u.hasParam <;> simp_all

/-- The leaf scanner's early-return marker denotes the presence of a parameter. -/
def parameterResult : Sum Unit Unit → Bool
  | .inl _ => true
  | .inr _ => false

/-- Scanning a constant's universe arguments implements disjunction of parameter occurrence. -/
theorem parameters_loop_spec {names source params levels}
    (hi : NamesInjective names) (hw : LevelArenaWF names source) (hp : params.val = []) :
    ∀ index us out,
      List.Forall₂ (LevelReads names source) (levels.val.drop index.val) us →
      verified_leaf_scope.parameters_loop source params levels index = ok out →
      parameterResult out = us.any ConLeche.Level.hasParam := by
  partial_induct verified_leaf_scope.parameters_loop
  intro rec ih index us out ha h
  dsimp only at h
  split at h
  · next hlt =>
    have hlt' : index.val < levels.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hlt'] at ha
    cases ha with
    | @cons indexRead u ids rest hr hrs =>
      obtain ⟨value, hv, h⟩ := bind_eq_ok h
      have hv' : value = levels.val[index.val] := by
        unfold Slice.index_usize at hv
        split at hv <;> simp_all
      obtain ⟨allowed, hb, h⟩ := bind_eq_ok h
      rw [hv'] at hb
      have hallowed := allowed_empty_spec hi hw hr hp hb
      cases allowed with
      | false =>
        cases Result.ok_injective h
        simp only [parameterResult, List.any_cons]
        have htrue : u.hasParam = true := by
          have he := congrArg Bool.not hallowed
          simpa only [Bool.not_false, Bool.not_not] using he.symm
        simp only [htrue, Bool.true_or]
      | true =>
        obtain ⟨next, hn, h⟩ := bind_eq_ok h
        have hs := UScalar.add_equiv index 1#usize
        rw [hn] at hs
        simp only [Result.match.ok] at hs
        have hrs' : List.Forall₂ (LevelReads names source) (levels.val.drop next.val) rest := by
          simpa only [hs.2.1, show (1#usize : Usize).val = 1 from rfl] using hrs
        have hr' := ih next _ out hrs' h
        simp only [List.any_cons]
        have hzero : u.hasParam = false := by
          have he := congrArg Bool.not hallowed
          simpa only [Bool.not_true, Bool.not_not] using he.symm
        simpa [hzero] using hr'
  · cases Result.ok_injective h
    have hge : levels.val.length ≤ index.val := by scalar_tac
    rw [List.drop_eq_nil_iff.mpr hge] at ha
    cases ha
    rfl

/-- Universe scanning supplies the exact leaf metadata flag used by public construction. -/
theorem parameters_spec {t env locals node x leaf}
    (hi : NamesInjective env.name_keys) (hw : TermsWF t env locals)
    (hr : NodeReads t env locals node x)
    (h : verified_leaf_scope.parameters node t.u.levels = ok leaf) :
    match node with
    | .Sort _ | .Const _ _ => leaf = storedHasLevelParam x
    | _ => True := by
  unfold verified_leaf_scope.parameters at h
  simp only [lift, bind_ok] at h
  cases hr with
  | sort hu =>
    obtain ⟨allowed, ha, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hs := allowed_empty_spec hi hw.levels hu (by rfl) ha
    simp [storedHasLevelParam, hs]
  | const hn hus =>
    obtain ⟨levels, hl, h⟩ := bind_eq_ok h
    obtain ⟨out, ho, h⟩ := bind_eq_ok h
    have hlevels := universe_args_slice hl
    have hs := parameters_loop_spec hi hw.levels (by rfl)
      0#usize _ out (by simpa only [hlevels, List.drop_zero, show (0#usize : Usize).val = 0 from rfl] using hus) ho
    cases out <;> cases Result.ok_injective h <;> exact hs
  | bound | free | app | lam | pi | letE | proj | nat | str => trivial

end Kernel.Proof.Terms
