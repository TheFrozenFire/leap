import Proof.Spec.ExecutionLeafTables
import Proof.Spec.ExecutionBeta
import Proof.Nbe.NatPrimitiveBE
import Proof.Nbe.NeutralPrimitiveBE

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint

namespace Kernel.Proof.ModelConstruction
open Nbe

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Neutral interning preserves both companion-proof storage tables. -/
theorem neutralApp_support_tables {self f elim v self'}
    (called : nbe.Engine.neutral_app self f elim = ok (v, self')) :
    (self'.s.eval, self'.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  have h := called
  unfold nbe.Engine.neutral_app at h
  obtain ⟨stage, hstage, h⟩ := bind_eq_ok h
  have hids : match stage with
      | .inl (_, s, _, _, _) => (s.eval, s.local_ids) = (self.s.eval, self.s.local_ids)
      | .inr (_, en) => (en.s.eval, en.s.local_ids) = (self.s.eval, self.s.local_ids) := by
    cases elim with
    | App a =>
      obtain ⟨_, _, hstage⟩ := bind_eq_ok hstage
      obtain ⟨⟨probe, _⟩, _, hstage⟩ := bind_eq_ok hstage
      cases probe <;> cases Result.ok_injective hstage <;> rfl
    | Proj n i =>
      obtain ⟨hit, _, hstage⟩ := bind_eq_ok hstage
      cases hit <;> cases Result.ok_injective hstage <;> rfl
  have he : (self'.s.eval, self'.s.local_ids) = (self.s.eval, self.s.local_ids) := by
    cases stage with
    | inr p =>
      cases Result.ok_injective h
      exact hids
    | inl p =>
      rcases p with ⟨e, s, f, elim, slot⟩
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, en⟩, hp, h⟩ := bind_eq_ok h
      have he := (push_support_tables hp).trans hids
      cases slot with
      | none =>
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact he
      | some slot =>
        cases elim with
        | App a =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact he
        | Proj n i =>
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact he
  exact he


universe v
variable {V : Type v} {source : Reading V}

private theorem nat_return_support_tables {self number out}
    (called : (do
      let (value, engine) ← nbe.Engine.nat self number
      ok (core.result.Result.Ok value, engine)) =
        (ok out : Result (core.result.Result nbe.V nbe.Failure × nbe.Engine))) :
    (out.2.s.eval, out.2.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  obtain ⟨⟨value, engine⟩, interned, called⟩ := bind_eq_ok called
  cases Result.ok_injective called
  exact nat_support_tables interned

private theorem neutral_return_support_tables {self fn argument out}
    (called : (do
      let (value, engine) ← nbe.Engine.neutral_app self fn (.App argument)
      ok (core.result.Result.Ok value, engine)) =
        (ok out : Result (core.result.Result nbe.V nbe.Failure × nbe.Engine))) :
    (out.2.s.eval, out.2.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  obtain ⟨⟨value, engine⟩, interned, called⟩ := bind_eq_ok called
  cases Result.ok_injective called
  exact neutralApp_support_tables interned

attribute [local irreducible] nbe.Engine.nat nbe.Engine.neutral_app

/-- Non-beta application interns a neutral or successor, or returns an error,
without modifying the evaluation or local-identity tables. -/
theorem apply_nonlambda_support_tables {names self fn argument out fs}
    (notLambda : ∀ domain env body,
      (Rd.ofEngine names self).slotVal fn ≠ some (.Lam domain env body))
    (called : Proof.Core.apply (Proof.Core.body fs) self fn argument = ok out) :
    (out.2.s.eval, out.2.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  dsimp only [Proof.Core.apply, Proof.Core.body] at called
  obtain ⟨view, viewed, called⟩ := bind_eq_ok called
  obtain ⟨node, indexed, called⟩ := bind_eq_ok called
  have stored := view_val_slot (names := names) viewed indexed
  cases node with
  | Lam domain env body => exact (notLambda domain env body stored).elim
  | Neutral head spine =>
    dsimp only at called
    cases head with
    | Const n levels cls =>
      dsimp only at called
      by_cases empty : spine = 0#u32
      · subst spine
        simp only at called
        cases cls with
        | Constructor =>
          obtain ⟨isSucc, _, called⟩ := bind_eq_ok called
          cases isSucc with
          | false => exact neutral_return_support_tables called
          | true =>
            obtain ⟨view2, _, called⟩ := bind_eq_ok called
            obtain ⟨number, _, called⟩ := bind_eq_ok called
            cases number with
            | none => exact neutral_return_support_tables called
            | some num =>
              iterate 4 obtain ⟨_, _, called⟩ := bind_eq_ok called
              exact nat_return_support_tables called
        | _ => exact neutral_return_support_tables called
      · simp only at called
        split at called
        · contradiction
        · exact neutral_return_support_tables called
    | _ => exact neutral_return_support_tables called
  | _ =>
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    cases Result.ok_injective called
    rfl

/-- Single application keeps the actual ordinary result and root-independent
scoped replay, together with memo provenance and output-frame support flow. -/
def DependencyApplySemantics (history : Spec.DeclHistory) (W : World) (source : Reading V)
    (names : verified_arena.Arena env.NameKey)
    (applyFn : nbe.Engine → nbe.V → nbe.V →
      Result (core.result.Result nbe.V nbe.Failure × nbe.Engine)) : Prop :=
  ∀ self fn argument out, applyFn self fn argument = ok out →
    ∀ ghost frame fnValue argumentValue, Inv W ghost frame names self →
      EvalSupportCache history W source ghost (Rd.ofEngine names self) →
      ReadsVal (Rd.ofEngine names self) fn fnValue →
      ReadsVal (Rd.ofEngine names self) argument argumentValue →
      fnValue.Below frame.depth → argumentValue.Below frame.depth →
      ghost.UsableVal frame fn → ghost.UsableVal frame argument →
      DependencyEnginePost history W source names ghost frame self out
        (fun laterFrame laterGhost =>
          ValOut (fun k => fnValue.Below k ∧ argumentValue.Below k) (ghost.pairOrigin fn argument)
            (fun replay result => Derives W replay (.apply fnValue argumentValue result) ∧
              ∀ root,
                Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
                  (.frame replay) →
                Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
                  (.value fnValue) →
                Supported source (fun n => Spec.Installed history n ∧ Spec.DependsOn history root n)
                  (.value argumentValue) →
                DependencyDerives history root W source replay (.apply fnValue argumentValue result))
            laterFrame laterGhost)

/-- The generated single-application body composes beta provenance and
interning evidence without replacing any returned value or ghost. -/
theorem apply_dependency_body {history W names fs}
    (ordinary : CoreSpec W names fs) (matching : ReadingMatches W source)
    (evaluate : DependencyEvalSemantics history W source names (Proof.Core.eval fs)) :
    DependencyApplySemantics history W source names (Proof.Core.apply (Proof.Core.body fs)) := by
  intro self fn argument out called ghost frame fnValue argumentValue invariant cache
    fnRead argumentRead fnBelow argumentBelow fnUsable argumentUsable
  cases fnValue with
  | lam domain capture body =>
    exact apply_beta_dependency_body evaluate invariant cache fnRead argumentRead
      fnBelow argumentBelow fnUsable argumentUsable called
  | neutral head spine =>
    obtain ⟨laterGhost, laterFrame, ghosts, frames, valid, storage, post⟩ :=
      apply_body W names fs ordinary (NeedsBE.nat_spec W names) (NeedsBE.neutralApp_spec W names)
        self fn argument out called ghost frame (.neutral head spine) argumentValue
          invariant fnRead argumentRead fnBelow argumentBelow fnUsable argumentUsable
    have notLambda : ∀ domain env body,
        (Rd.ofEngine names self).slotVal fn ≠ some (.Lam domain env body) := by
      intro domain env body same
      (cases fnRead; simp_all)
    have sameTables := apply_nonlambda_support_tables notLambda called
    have sameIds : out.2.s.local_ids = self.s.local_ids := congrArg Prod.snd sameTables
    refine ⟨laterGhost, laterFrame, ghosts, frames, valid, storage,
      cache.mono storage.toStoreExtends ghosts (congrArg Prod.fst sameTables),
      .of_zero_footprint invariant.frame valid.frame frames (fun _ _ _ _ _ => by rw [sameIds]), ?_⟩
    intro handle success
    obtain ⟨result, represented, below, origin, checked⟩ := post handle success
    refine ⟨result, represented, below, origin, ?_⟩
    intro replay current allowed parameters scope
    have applied := checked replay current allowed parameters scope
    exact ⟨applied, fun _ support fnSupport argSupport =>
      scoped_neutral_apply matching applied support fnSupport argSupport⟩
  | _ =>
    obtain ⟨laterGhost, laterFrame, ghosts, frames, valid, storage, post⟩ :=
      apply_body W names fs ordinary (NeedsBE.nat_spec W names) (NeedsBE.neutralApp_spec W names)
        self fn argument out called ghost frame _ argumentValue
          invariant fnRead argumentRead fnBelow argumentBelow fnUsable argumentUsable
    have notLambda : ∀ domain env body,
        (Rd.ofEngine names self).slotVal fn ≠ some (.Lam domain env body) := by
      intro domain env body same
      (cases fnRead; simp_all)
    have sameTables := apply_nonlambda_support_tables notLambda called
    have sameIds : out.2.s.local_ids = self.s.local_ids := congrArg Prod.snd sameTables
    refine ⟨laterGhost, laterFrame, ghosts, frames, valid, storage,
      cache.mono storage.toStoreExtends ghosts (congrArg Prod.fst sameTables),
      .of_zero_footprint invariant.frame valid.frame frames (fun _ _ _ _ _ => by rw [sameIds]), ?_⟩
    intro handle success
    obtain ⟨result, represented, below, origin, checked⟩ := post handle success
    have impossible := checked.here valid.current (frames.allows (LocalOrigin.join_allows fnUsable argumentUsable))
    cases impossible

end Kernel.Proof.ModelConstruction
