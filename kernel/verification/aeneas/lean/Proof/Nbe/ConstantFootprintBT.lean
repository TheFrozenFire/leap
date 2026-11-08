import Proof.Nbe.NeedsBT
import Proof.Nbe.TypingCacheBT
import Proof.Nbe.PrefixOrigin
import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A substitution root changes only universe substitution and environment storage. -/
theorem subst_root_prefix_state {self : nbe.Engine} {n levels out}
    (call : nbe.Engine.subst_root self n levels = ok out) :
    out.2.s.local_ids = self.s.local_ids ∧ out.2.s.locals = self.s.locals ∧
      out.2.s.eval = self.s.eval := by
  unfold nbe.Engine.subst_root at call
  obtain ⟨view, _, call⟩ := bind_eq_ok call
  obtain ⟨decl, _, call⟩ := bind_eq_ok call
  cases decl with
  | Err err => cases Result.ok_injective call; exact ⟨rfl, rfl, rfl⟩
  | Ok decl =>
    obtain ⟨identity, _, call⟩ := bind_eq_ok call
    cases identity with
    | true => cases Result.ok_injective call; exact ⟨rfl, rfl, rfl⟩
    | false =>
      obtain ⟨found, _, call⟩ := bind_eq_ok call
      cases found with
      | some subst =>
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact ⟨rfl, rfl, rfl⟩
      | none =>
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact ⟨rfl, rfl, rfl⟩

/-- Constant typing creates no term-level locals and returns a type inside every local prefix. -/
def ConstTypeFootprintContract (W : World) (names : verified_arena.Arena env.NameKey)
    (f : nbe.Engine → U32 → nbe.List →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self constant levels out, f self constant levels = ok out → ∀ G Δ us,
    Inv W G Δ names self → (Rd.ofEngine names self).LvlsReads levels us →
    ∀ n, StorePrefixInv W (Rd.ofEngine names self) → PrefixPost W names n self out

/-- The constant-type body bounds memo replay by independent origin and fresh evaluation by source syntax. -/
theorem const_type_footprint_body (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) (ih : CoreSpec W names fs)
    (root : SubstRootBT W names) :
    ConstTypeFootprintContract W names (Proof.Core.const_type (Proof.Core.body fs)) := by
  intro self constant levels out call G Δ us inv read n prefixes
  dsimp only [Proof.Core.const_type, Proof.Core.body] at call
  obtain ⟨found, queried, call⟩ := bind_eq_ok call
  have lookup := get_constBT queried
  cases found with
  | some t =>
    cases Result.ok_injective call
    obtain ⟨_, T, _, hT, _, independent, _⟩ := inv.cache.constTypes constant levels t lookup
    exact ⟨.refl _ _, prefixes, fun r hr => by
      cases hr
      exact ⟨T, hT, hT.independentPrefix inv.handles independent n⟩⟩
  | none =>
    obtain ⟨view, viewed, call⟩ := bind_eq_ok call
    obtain ⟨decl, declared, call⟩ := bind_eq_ok call
    cases decl with
    | Err err =>
      cases Result.ok_injective call
      exact ⟨.refl _ _, prefixes, fun _ hr => by cases hr⟩
    | Ok decl =>
      obtain ⟨di, hdi, params, ty, free⟩ := declView_of_invBT W names self view constant decl G Δ viewed declared inv
      obtain ⟨ls, listed, call⟩ := bind_eq_ok call
      split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact ⟨.refl _ _, prefixes, fun _ hr => by cases hr⟩
      · rename_i hlen
        have harity : di.params.length = us.length := by
          have hh : decl.params.val.length = ls.val.length := by simpa using hlen
          have hl := view_levels_lengthBT viewed listed read
          omega
        obtain ⟨⟨r, en⟩, rooted, call⟩ := bind_eq_ok call
        obtain ⟨G1, Δ1, _, frame1, inv1, growth1, result1⟩ :=
          root self constant levels _ rooted G Δ us di inv read hdi harity
        have same := subst_root_prefix_state rooted
        have prefixes1 := prefixes.transfer growth1 same.2.1 same.2.2
        have foot1 : LocalFootprint n self en := .of_eq (congrArg (·.contents) same.1)
        cases r with
        | Err err =>
          cases Result.ok_injective call
          exact ⟨foot1, prefixes1, fun _ hr => by cases hr⟩
        | Ok env =>
          obtain ⟨henv, independent⟩ := result1 env rfl
          obtain ⟨⟨r2, en2⟩, evaluated, call⟩ := bind_eq_ok call
          obtain ⟨foot2, prefixes2, bounded⟩ := ih.eval_footprint en env decl.ty _ evaluated
            G1 Δ1 (CEnv.root di.params us) inv1 henv trivial
            (by change (G1.handles.env env).Allows Δ1; rw [independent]; trivial)
            (.of_no_free (ty ▸ free)) n prefixes1 (.of_no_free (ty ▸ free)) trivial
          cases r2 with
          | Err err =>
            cases Result.ok_injective call
            exact ⟨foot1.trans foot2, prefixes2, fun _ hr => by cases hr⟩
          | Ok t =>
            obtain ⟨⟨_, tab⟩, _, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
            have growth2 := constTypes_store_extendsBT (Rd.ofEngine names en2) tab
            exact ⟨(foot1.trans foot2).trans (.of_eq rfl), prefixes2.transfer growth2 rfl rfl,
              fun r hr => by cases hr; exact (bounded t rfl).mono growth2⟩

end Kernel.Proof.Nbe
