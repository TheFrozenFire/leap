import Layered.Stateful.EngineNamesCore

/-! Name preservation for recursor reduction. -/

open Aeneas Aeneas.Std Result Kernel KernelModel
open Layered.Stateful

-- The iota body carries many returned call equations through its nested branches.
-- The frames have already recorded their name facts when these goals are closed.
local macro_rules
  | `(tactic| names_core_close) =>
    `(tactic| first
      | exact True.intro
      | assumption
      | phys_bool_absurd
      | with_reducible rfl
      | exact decl_params_slice_names (by assumption)
      | names_decide_true
      | (phys_clear_calls
         names_normalize
         all_goals first | names_slot_write | names_close_leaf | names_closure_rebuild))

names_core_steps Proof.Core.iota
