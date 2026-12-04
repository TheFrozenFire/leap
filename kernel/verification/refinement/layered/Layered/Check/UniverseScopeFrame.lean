import Kernel.Funs
import Layered.Check.Unwind

/-!
# State preserved by the universe-scope check

The fast parameter check updates its memo tables and worklists. Restoring
those fields recovers its input state.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Check

def restoreUniverseScopeCaches (saved current : parse.Input) : parse.Input :=
  { current with
    level_param_ids := saved.level_param_ids
    level_masks := saved.level_masks
    expr_param_ok := saved.expr_param_ok
    param_mask_table := saved.param_mask_table
    param_mask_ids := saved.param_mask_ids
    param_todo := saved.param_todo
    param_marked := saved.param_marked }

private theorem universeScopeFrame_trans {a b c : parse.Input}
    (h₁ : restoreUniverseScopeCaches b a = b) (h₂ : restoreUniverseScopeCaches c b = c) :
    restoreUniverseScopeCaches c a = c := by
  change restoreUniverseScopeCaches c (restoreUniverseScopeCaches b a) = c
  rw [h₁, h₂]

private theorem restore_frame (saved : parse.Input) {a b : parse.Input}
    (h : restoreUniverseScopeCaches b a = b) :
    restoreUniverseScopeCaches saved a = restoreUniverseScopeCaches saved b := by
  change restoreUniverseScopeCaches saved (restoreUniverseScopeCaches b a) = _
  rw [h]

open Lean Elab Tactic Meta in
/-- Express every frame equality using the original input's saved caches. -/
elab "restore_frames " saved:ident : tactic => withMainContext do
  let original := (← getLocalDeclFromUserName saved.getId).toExpr
  let mut frames := #[]
  for decl in (← getLCtx) do
    let type ← whnfR decl.type
    let some (_, lhs, _) := type.eq? | continue
    unless lhs.consumeMData.getAppFn.isConstOf ``restoreUniverseScopeCaches do continue
    frames := frames.push decl.toExpr
  for evidence in frames.reverse do
    if (← getGoals).isEmpty then break
    let frame ← mkAppM ``restore_frame #[original, evidence]
    let goal ← getMainGoal
    let localName ← mkFreshUserName (Name.mkSimple "hFrame")
    let goal ← goal.assert localName (← inferType frame) frame
    let (_, goal) ← goal.intro1P
    replaceMainGoal [goal]
    let localIdent := mkIdent localName
    evalTactic (← `(tactic| try rw [$localIdent:ident]))

private theorem level_param_bit_frame {self self' : parse.Input} {nm : U32} {o : Option U64}
    (h : parse.Input.level_param_bit self nm = ok (o, self')) :
    restoreUniverseScopeCaches self self' = self := by
  unfold parse.Input.level_param_bit at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

private theorem params_scan_frame :
    ∀ (i : parse.Input) (root : U32) (decl_mask : U64) (mask_id root_id : U8)
      (out : parse.Input × Bool × Bool),
      parse.Input.params_within_fast_loop0_loop0 i root decl_mask mask_id root_id = ok out →
        restoreUniverseScopeCaches i out.1 = i := by
  partial_induct parse.Input.params_within_fast_loop0_loop0
  intro loop ih i root decl_mask mask_id root_id out h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | exact universeScopeFrame_trans (ih _ _ _ _ _ _ h) rfl

private theorem params_scan_frame' {i : parse.Input} {root : U32} {decl_mask : U64}
    {mask_id root_id : U8} {out : parse.Input × Bool × Bool}
    (h : parse.Input.params_within_fast_loop0_loop0 i root decl_mask mask_id root_id = ok out) :
    restoreUniverseScopeCaches i out.1 = i :=
  params_scan_frame i root decl_mask mask_id root_id out h

private theorem params_restore_frame :
    ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter (U32 × U8))) (i i' : parse.Input),
      parse.Input.params_within_fast_loop0_loop1 iter i = ok i' →
        restoreUniverseScopeCaches i i' = i := by
  partial_induct parse.Input.params_within_fast_loop0_loop1
  intro loop ih iter i i' h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | exact universeScopeFrame_trans (ih _ _ _ h) rfl

private theorem params_restore_frame'
    {iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter (U32 × U8))} {i i' : parse.Input}
    (h : parse.Input.params_within_fast_loop0_loop1 iter i = ok i') :
    restoreUniverseScopeCaches i i' = i :=
  params_restore_frame iter i i' h

private theorem params_within_loop_frame (params : Slice U32) (root : U32) :
    ∀ (iter : core.slice.iter.Iter U32) (self : parse.Input) (decl_mask : U64) (out : Bool × parse.Input),
      parse.Input.params_within_fast_loop0 params iter self root decl_mask = ok out →
        restoreUniverseScopeCaches self out.2 = self := by
  partial_induct parse.Input.params_within_fast_loop0
  intro loop ih iter self decl_mask out h
  unwind h using [level_param_bit_frame, params_scan_frame', params_restore_frame']
  all_goals
    first
    | cases Result.ok_injective h
    | have hrec := ih _ _ _ _ h
    clear_steps
    try dsimp only
    restore_frames self
    all_goals rfl

theorem params_within_fast_frame {self self' : parse.Input} {root : U32}
    {params : Slice U32} {b : Bool}
    (h : parse.Input.params_within_fast self root params = ok (b, self')) :
    restoreUniverseScopeCaches self self' = self := by
  unfold parse.Input.params_within_fast at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact params_within_loop_frame params root _ self 0#u64 (b, self') h

#print axioms params_within_fast_frame

end Layered.Check
