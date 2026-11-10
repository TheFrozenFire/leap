import Proof.Spec.ExecutionContracts

open Aeneas Aeneas.Std Result ConLeche Proof.Fixpoint

namespace Kernel.Proof.ModelConstruction
open Nbe

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Value allocation does not write the evaluation and local-identity tables. -/
theorem push_support_tables {self value handle engine}
    (called : nbe.Engine.push self value = ok (handle, engine)) :
    (engine.s.eval, engine.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  obtain ⟨_, _, _, rfl⟩ := push_structure called
  rfl

/-- Natural-value interning retains evaluation and local-identity entries. -/
theorem nat_support_tables {self number handle engine}
    (called : nbe.Engine.nat self number = ok (handle, engine)) :
    (engine.s.eval, engine.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  unfold nbe.Engine.nat at called
  obtain ⟨found, _, called⟩ := bind_eq_ok called
  cases found with
  | some handle => cases Result.ok_injective called; rfl
  | none =>
    iterate 4 obtain ⟨_, _, called⟩ := bind_eq_ok called
    obtain ⟨⟨handle, pushed⟩, allocated, called⟩ := bind_eq_ok called
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    cases Result.ok_injective called
    simpa only using push_support_tables allocated

/-- Sort-value interning retains evaluation and local-identity entries. -/
theorem sort_support_tables {self level handle engine}
    (called : nbe.Engine.sort self level = ok (handle, engine)) :
    (engine.s.eval, engine.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  unfold nbe.Engine.sort at called
  obtain ⟨found, _, called⟩ := bind_eq_ok called
  cases found with
  | some handle => cases Result.ok_injective called; rfl
  | none =>
    obtain ⟨⟨handle, pushed⟩, allocated, called⟩ := bind_eq_ok called
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    cases Result.ok_injective called
    simpa only using push_support_tables allocated

/-- Constant-head interning retains evaluation and local-identity entries. -/
theorem constant_support_tables {self nm levels handle engine}
    (called : nbe.Engine.constant self nm levels = ok (handle, engine)) :
    (engine.s.eval, engine.s.local_ids) = (self.s.eval, self.s.local_ids) := by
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
      simpa only using push_support_tables allocated
    · cases Result.ok_injective called
      simpa only using push_support_tables allocated

/-- Universe-list interning retains evaluation and local-identity entries. -/
theorem list_support_tables {self levels handle engine}
    (called : nbe.Engine.list self levels = ok (handle, engine)) :
    (engine.s.eval, engine.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  unfold nbe.Engine.list at called
  obtain ⟨found, _, called⟩ := bind_eq_ok called
  cases found with
  | some handle => cases Result.ok_injective called; rfl
  | none =>
    iterate 4 obtain ⟨_, _, called⟩ := bind_eq_ok called
    cases Result.ok_injective called
    rfl

/-- Literal-value interning writes only its own tables and allocated values. -/
theorem literal_support_tables {self term handle engine}
    (called : nbe.Engine.literal self term = ok (handle, engine)) :
    (engine.s.eval, engine.s.local_ids) = (self.s.eval, self.s.local_ids) := by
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
      simpa only using nat_support_tables made
    · obtain ⟨⟨handle, allocated⟩, made, called⟩ := bind_eq_ok called
      obtain ⟨_, _, called⟩ := bind_eq_ok called
      cases Result.ok_injective called
      simpa only using push_support_tables made

/-- Universe substitution retains evaluation and local-identity entries on every return path. -/
theorem substLevel_support_tables {self env level result engine}
    (called : nbe.Engine.subst_level self env level = ok (result, engine)) :
    (engine.s.eval, engine.s.local_ids) = (self.s.eval, self.s.local_ids) := by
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

/-- Recursive universe import retains the evaluation and local-identity tables while interning
levels and their import handles. -/
theorem importLevel_support_tables : ∀ self level result engine,
    nbe.Engine.import_level self level = ok (result, engine) → (engine.s.eval, engine.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  partial_induct nbe.Engine.import_level
  intro recurse ih self level result engine called
  obtain ⟨found, _, called⟩ := bind_eq_ok called
  cases found with
  | some result => cases Result.ok_injective called; rfl
  | none =>
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    obtain ⟨source, _, called⟩ := bind_eq_ok called
    obtain ⟨⟨middle, node⟩, built, called⟩ := bind_eq_ok called
    have same : (middle.s.eval, middle.s.local_ids) = (self.s.eval, self.s.local_ids) := by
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

/-- The constant-universe loop retains evaluation and local-identity entries across every
imported argument. -/
theorem constLevelsLoop_support_tables : ∀ iter self levels engine result,
    nbe.Engine.const_levels_loop iter self levels = ok (engine, result) →
      (engine.s.eval, engine.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  partial_induct nbe.Engine.const_levels_loop
  intro recurse ih iter self levels engine result called
  obtain ⟨⟨found, next⟩, _, called⟩ := bind_eq_ok called
  cases found with
  | none => cases Result.ok_injective called; rfl
  | some level =>
    obtain ⟨⟨imported, after⟩, importedCall, called⟩ := bind_eq_ok called
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    exact (ih _ _ _ _ _ called).trans (importLevel_support_tables _ _ _ _ importedCall)

/-- Constant-universe extraction writes no evaluation and local-identity entries. -/
theorem constLevels_support_tables {self term result engine}
    (called : nbe.Engine.const_levels self term = ok (result, engine)) :
    (engine.s.eval, engine.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  unfold nbe.Engine.const_levels at called
  obtain ⟨found, _, called⟩ := bind_eq_ok called
  cases found with
  | some result => cases Result.ok_injective called; rfl
  | none =>
    iterate 5 obtain ⟨_, _, called⟩ := bind_eq_ok called
    obtain ⟨⟨after, levels⟩, loop, called⟩ := bind_eq_ok called
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    obtain ⟨⟨result, listed⟩, interned, called⟩ := bind_eq_ok called
    have same := (list_support_tables interned).trans (constLevelsLoop_support_tables _ _ _ _ _ loop)
    iterate 3 obtain ⟨_, _, called⟩ := bind_eq_ok called
    split at called
    · obtain ⟨_, _, called⟩ := bind_eq_ok called
      cases Result.ok_injective called
      exact same
    · cases Result.ok_injective called
      exact same

/-- The universe-list substitution loop retains evaluation and local-identity entries across
all substituted arguments. -/
theorem substListLoop_support_tables (env : nbe.EnvId) : ∀ iter self levels engine result,
    nbe.Engine.subst_list_loop iter self env levels = ok (engine, result) →
      (engine.s.eval, engine.s.local_ids) = (self.s.eval, self.s.local_ids) := by
  partial_induct nbe.Engine.subst_list_loop
  intro recurse ih iter self levels engine result called
  obtain ⟨⟨found, next⟩, _, called⟩ := bind_eq_ok called
  cases found with
  | none => cases Result.ok_injective called; rfl
  | some level =>
    obtain ⟨⟨substituted, after⟩, substitutedCall, called⟩ := bind_eq_ok called
    obtain ⟨_, _, called⟩ := bind_eq_ok called
    exact (ih _ _ _ _ _ called).trans (substLevel_support_tables substitutedCall)

/-- Universe-list substitution writes no evaluation and local-identity entries. -/
theorem substList_support_tables {self env levels result engine}
    (called : nbe.Engine.subst_list self env levels = ok (result, engine)) :
    (engine.s.eval, engine.s.local_ids) = (self.s.eval, self.s.local_ids) := by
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
        exact (list_support_tables interned).trans (substListLoop_support_tables _ _ _ _ _ _ loop)

end Kernel.Proof.ModelConstruction
