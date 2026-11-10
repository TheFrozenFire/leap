import Proof.Spec.ExecutionContracts

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint

namespace Kernel.Proof.ModelConstruction
open Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Value allocation does not write the evaluation table. -/
theorem push_eval_table {self value handle engine}
    (called : nbe.Engine.push self value = ok (handle, engine)) :
    engine.s.eval = self.s.eval := by
  obtain ⟨_, _, _, rfl⟩ := push_structure called
  rfl

/-- Natural-value interning retains evaluation entries. -/
theorem nat_eval_table {self number handle engine}
    (called : nbe.Engine.nat self number = ok (handle, engine)) :
    engine.s.eval = self.s.eval := by
  unfold nbe.Engine.nat at called
  obtain ⟨found, _, called⟩ := bind_eq_ok called
  cases found with
  | some handle => cases Result.ok_injective called; rfl
  | none =>
    iterate 4 obtain ⟨_, _, called⟩ := bind_eq_ok called
    obtain ⟨⟨handle, pushed⟩, allocated, called⟩ := bind_eq_ok called
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    cases Result.ok_injective called
    simpa only using push_eval_table allocated

/-- Sort-value interning retains evaluation entries. -/
theorem sort_eval_table {self level handle engine}
    (called : nbe.Engine.sort self level = ok (handle, engine)) :
    engine.s.eval = self.s.eval := by
  unfold nbe.Engine.sort at called
  obtain ⟨found, _, called⟩ := bind_eq_ok called
  cases found with
  | some handle => cases Result.ok_injective called; rfl
  | none =>
    obtain ⟨⟨handle, pushed⟩, allocated, called⟩ := bind_eq_ok called
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    cases Result.ok_injective called
    simpa only using push_eval_table allocated

/-- Constant-head interning retains evaluation entries. -/
theorem constant_eval_table {self nm levels handle engine}
    (called : nbe.Engine.constant self nm levels = ok (handle, engine)) :
    engine.s.eval = self.s.eval := by
  unfold nbe.Engine.constant at called
  obtain ⟨_, _, called⟩ := bind_eq_ok called
  obtain ⟨found, _, called⟩ := bind_eq_ok called
  cases found with
  | some handle => cases Result.ok_injective called; rfl
  | none =>
    iterate 4 obtain ⟨_, _, called⟩ := bind_eq_ok called
    obtain ⟨⟨handle, pushed⟩, allocated, called⟩ := bind_eq_ok called
    split at called
    · obtain ⟨_, _, called⟩ := bind_eq_ok called
      cases Result.ok_injective called
      simpa only using push_eval_table allocated
    · cases Result.ok_injective called
      simpa only using push_eval_table allocated

/-- Universe-list interning retains evaluation entries. -/
theorem list_eval_table {self levels handle engine}
    (called : nbe.Engine.list self levels = ok (handle, engine)) :
    engine.s.eval = self.s.eval := by
  unfold nbe.Engine.list at called
  obtain ⟨found, _, called⟩ := bind_eq_ok called
  cases found with
  | some handle => cases Result.ok_injective called; rfl
  | none =>
    iterate 4 obtain ⟨_, _, called⟩ := bind_eq_ok called
    cases Result.ok_injective called
    rfl

/-- Literal-value interning writes only its own tables and allocated values. -/
theorem literal_eval_table {self term handle engine}
    (called : nbe.Engine.literal self term = ok (handle, engine)) :
    engine.s.eval = self.s.eval := by
  unfold nbe.Engine.literal at called
  obtain ⟨found, _, called⟩ := bind_eq_ok called
  cases found with
  | some handle => cases Result.ok_injective called; rfl
  | none =>
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    obtain ⟨node, _, called⟩ := bind_eq_ok called
    split at called
    · obtain ⟨_, _, called⟩ := bind_eq_ok called
      obtain ⟨_, _, called⟩ := bind_eq_ok called
      obtain ⟨⟨handle, allocated⟩, made, called⟩ := bind_eq_ok called
      obtain ⟨_, _, called⟩ := bind_eq_ok called
      cases Result.ok_injective called
      simpa only using nat_eval_table made
    · obtain ⟨⟨handle, allocated⟩, made, called⟩ := bind_eq_ok called
      obtain ⟨_, _, called⟩ := bind_eq_ok called
      cases Result.ok_injective called
      simpa only using push_eval_table made

/-- Universe substitution retains evaluation entries on every return path. -/
theorem substLevel_eval_table {self env level result engine}
    (called : nbe.Engine.subst_level self env level = ok (result, engine)) :
    engine.s.eval = self.s.eval := by
  unfold nbe.Engine.subst_level at called
  obtain ⟨_, _, called⟩ := bind_eq_ok called
  obtain ⟨_, _, called⟩ := bind_eq_ok called
  split at called
  · cases Result.ok_injective called; rfl
  · obtain ⟨found, _, called⟩ := bind_eq_ok called
    cases found with
    | some result => cases Result.ok_injective called; rfl
    | none =>
      iterate 7 obtain ⟨_, _, called⟩ := bind_eq_ok called
      dsimp only at called
      split at called
      · iterate 3 obtain ⟨_, _, called⟩ := bind_eq_ok called
        cases Result.ok_injective called
        rfl
      · obtain ⟨_, _, called⟩ := bind_eq_ok called
        cases Result.ok_injective called
        rfl

/-- Recursive universe import retains the evaluation table while interning
levels and their import handles. -/
theorem importLevel_eval_table : ∀ self level result engine,
    nbe.Engine.import_level self level = ok (result, engine) → engine.s.eval = self.s.eval := by
  partial_induct nbe.Engine.import_level
  intro recurse ih self level result engine called
  obtain ⟨found, _, called⟩ := bind_eq_ok called
  cases found with
  | some result => cases Result.ok_injective called; rfl
  | none =>
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    obtain ⟨source, _, called⟩ := bind_eq_ok called
    obtain ⟨⟨middle, node⟩, built, called⟩ := bind_eq_ok called
    have same : middle.s.eval = self.s.eval := by
      cases source with
      | Zero | Param nm => cases Result.ok_injective built; rfl
      | Succ child =>
        obtain ⟨⟨childLevel, childEngine⟩, imported, built⟩ := bind_eq_ok built
        cases Result.ok_injective built
        exact ih _ _ _ _ imported
      | Max left right | IMax left right =>
        obtain ⟨⟨leftLevel, leftEngine⟩, importedLeft, built⟩ := bind_eq_ok built
        obtain ⟨⟨rightLevel, rightEngine⟩, importedRight, built⟩ := bind_eq_ok built
        cases Result.ok_injective built
        exact (ih _ _ _ _ importedRight).trans (ih _ _ _ _ importedLeft)
    iterate 3 obtain ⟨_, _, called⟩ := bind_eq_ok called
    split at called
    · obtain ⟨_, _, called⟩ := bind_eq_ok called
      cases Result.ok_injective called
      exact same
    · cases Result.ok_injective called
      exact same

/-- The constant-universe loop retains evaluation entries across every
imported argument. -/
theorem constLevelsLoop_eval_table : ∀ iter self levels engine result,
    nbe.Engine.const_levels_loop iter self levels = ok (engine, result) →
      engine.s.eval = self.s.eval := by
  partial_induct nbe.Engine.const_levels_loop
  intro recurse ih iter self levels engine result called
  obtain ⟨⟨found, next⟩, _, called⟩ := bind_eq_ok called
  cases found with
  | none => cases Result.ok_injective called; rfl
  | some level =>
    obtain ⟨⟨imported, after⟩, importedCall, called⟩ := bind_eq_ok called
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    exact (ih _ _ _ _ _ called).trans (importLevel_eval_table _ _ _ _ importedCall)

/-- Constant-universe extraction writes no evaluation entries. -/
theorem constLevels_eval_table {self term result engine}
    (called : nbe.Engine.const_levels self term = ok (result, engine)) :
    engine.s.eval = self.s.eval := by
  unfold nbe.Engine.const_levels at called
  obtain ⟨found, _, called⟩ := bind_eq_ok called
  cases found with
  | some result => cases Result.ok_injective called; rfl
  | none =>
    iterate 5 obtain ⟨_, _, called⟩ := bind_eq_ok called
    obtain ⟨⟨after, levels⟩, loop, called⟩ := bind_eq_ok called
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    obtain ⟨⟨result, listed⟩, interned, called⟩ := bind_eq_ok called
    have same := (list_eval_table interned).trans (constLevelsLoop_eval_table _ _ _ _ _ loop)
    iterate 3 obtain ⟨_, _, called⟩ := bind_eq_ok called
    split at called
    · obtain ⟨_, _, called⟩ := bind_eq_ok called
      cases Result.ok_injective called
      exact same
    · cases Result.ok_injective called
      exact same

/-- The universe-list substitution loop retains evaluation entries across
all substituted arguments. -/
theorem substListLoop_eval_table (env : nbe.EnvId) : ∀ iter self levels engine result,
    nbe.Engine.subst_list_loop iter self env levels = ok (engine, result) →
      engine.s.eval = self.s.eval := by
  partial_induct nbe.Engine.subst_list_loop
  intro recurse ih iter self levels engine result called
  obtain ⟨⟨found, next⟩, _, called⟩ := bind_eq_ok called
  cases found with
  | none => cases Result.ok_injective called; rfl
  | some level =>
    obtain ⟨⟨substituted, after⟩, substitutedCall, called⟩ := bind_eq_ok called
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    exact (ih _ _ _ _ _ called).trans (substLevel_eval_table substitutedCall)

/-- Universe-list substitution writes no evaluation entries. -/
theorem substList_eval_table {self env levels result engine}
    (called : nbe.Engine.subst_list self env levels = ok (result, engine)) :
    engine.s.eval = self.s.eval := by
  unfold nbe.Engine.subst_list at called
  obtain ⟨_, _, called⟩ := bind_eq_ok called
  obtain ⟨_, _, called⟩ := bind_eq_ok called
  split at called
  · cases Result.ok_injective called; rfl
  · split at called
    · cases Result.ok_injective called; rfl
    · obtain ⟨found, _, called⟩ := bind_eq_ok called
      cases found with
      | some result => cases Result.ok_injective called; rfl
      | none =>
        iterate 4 obtain ⟨_, _, called⟩ := bind_eq_ok called
        obtain ⟨⟨after, substituted⟩, loop, called⟩ := bind_eq_ok called
        obtain ⟨⟨result, listed⟩, interned, called⟩ := bind_eq_ok called
        obtain ⟨_, _, called⟩ := bind_eq_ok called
        cases Result.ok_injective called
        exact (list_eval_table interned).trans (substListLoop_eval_table _ _ _ _ _ _ loop)

end Kernel.Proof.ModelConstruction
