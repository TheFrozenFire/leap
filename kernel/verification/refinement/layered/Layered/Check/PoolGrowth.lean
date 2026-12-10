import Layered.Check.FlushFrames
import Layered.Check.InputBuilders
import Layered.Check.RecordedStore

/-! Transporting pooled stores and their readers across term, name and declaration growth. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (arenaCell arenaLen)
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

private theorem lvlEval_det {src : Nat → Option level_ast.Univ} {l : U32} {u₁ u₂ : Lvl}
    (h₁ : LvlEval src l u₁) (h₂ : LvlEval src l u₂) : u₁ = u₂ := by
  induction h₁ generalizing u₂ with
  | zero hc => cases h₂ with
    | zero _ => rfl
    | param hc2 | succ hc2 _ | max hc2 _ _ | imax hc2 _ _ => rw [hc] at hc2; cases hc2
  | param hc => cases h₂ with
    | param hc2 => rw [hc] at hc2; cases hc2; rfl
    | zero hc2 | succ hc2 _ | max hc2 _ _ | imax hc2 _ _ => rw [hc] at hc2; cases hc2
  | succ hc _ ih => cases h₂ with
    | succ hc2 h2' => rw [hc] at hc2; cases hc2; rw [ih h2']
    | zero hc2 | param hc2 | max hc2 _ _ | imax hc2 _ _ => rw [hc] at hc2; cases hc2
  | max hc _ _ iha ihb => cases h₂ with
    | max hc2 ha2 hb2 => rw [hc] at hc2; cases hc2; rw [iha ha2, ihb hb2]
    | zero hc2 | param hc2 | succ hc2 _ | imax hc2 _ _ => rw [hc] at hc2; cases hc2
  | imax hc _ _ iha ihb => cases h₂ with
    | imax hc2 ha2 hb2 => rw [hc] at hc2; cases hc2; rw [iha ha2, ihb hb2]
    | zero hc2 | param hc2 | succ hc2 _ | max hc2 _ _ => rw [hc] at hc2; cases hc2

private theorem worldExtends_staticWorld_dead
    {t₀ t₁ : term.Terms} {ev₀ ev₁ : env.Environment} {ctx : synthetic.Context}
    {rows₀ rows₁ : U32 → Option env.Decl}
    (hE₀ : EnvOK t₀ ev₀ ctx rows₀) (hE₁ : EnvOK t₁ ev₁ ctx rows₁)
    (hxN : TermArenasExtend t₀.scope t₁.scope)
    (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    (hxNm : ArenaExtends ev₀.names ev₁.names)
    (hSub : ∀ n d, rows₀ n = some d → rows₁ n = some d)
    (hAuthMono : ∀ n, NativeMatch t₀ ev₀ ctx n →
      NativeMatch t₁ ev₁ ctx n) :
    WorldExtends (staticWorld t₀ ev₀ ctx ctx.known) (staticWorld t₁ ev₁ ctx ctx.known) := by
  sorry

/-- The native operation of a slot reads its name cell: two environments with the same cell there agree on it. -/
theorem staticWorld_natOp_of_cell {t0 t1 : term.Terms} {ev0 ev1 : env.Environment} {ctx0 ctx1 : synthetic.Context}
    {kn0 kn1 : nbe.Known} {n : U32} (hwf0 : ArenaWF ev0.names) (hwf1 : ArenaWF ev1.names)
    (hcn : arenaCell ev1.names n.val = arenaCell ev0.names n.val) :
    (staticWorld t1 ev1 ctx1 kn1).natOp n = (staticWorld t0 ev0 ctx0 kn0).natOp n := by
  sorry

theorem storePool_extend_rows
    {inp inp' : parse.Input} {rows rows' : U32 → Option env.Decl}
    (hE : EnvOK inp.t inp.env inp.context rows)
    (hE' : EnvOK inp'.t inp'.env inp'.context rows')
    (hxN : TermArenasExtend inp.t.scope inp'.t.scope)
    (hxL : ArenaExtends inp.t.u.levels inp'.t.u.levels)
    (hxNm : ArenaExtends inp.env.names inp'.env.names)
    (hxK : ArenaExtends inp.env.name_keys inp'.env.name_keys)
    (hSub : ∀ n d, rows n = some d → rows' n = some d)
    (hStoresEq : inp'.stores = inp.stores)
    (hGenLe : inp.generations.val ≤ inp'.generations.val)
    (hCtxStep : (inp'.context = inp.context ∧ (inp'.context_reset = false → inp.context_reset = false)) ∨
      inp.generations.val < inp'.context.generation.val)
    (hJobsStep : ∀ j ∈ inp'.jobs.val, j ∈ inp.jobs.val ∨
      (j.context = inp'.context ∧ (inp'.context = inp.context → inp.context_reset = false)))
    (hPb : inp'.pending_batch = none)
    (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
      ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
      EnvOK inp.t inp.env ctx rows → ∀ n, NativeMatch inp.t inp.env ctx n →
        NativeMatch inp'.t inp'.env ctx n)
    (hPool : ∀ s ∈ inp.stores.val, StorePoolEntryOK inp rows s) :
    ∀ s ∈ inp'.stores.val, StorePoolEntryOK inp' rows' s := by
  sorry

end Layered.Check
