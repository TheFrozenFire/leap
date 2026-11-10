import Proof.Inductive.InputPreparationFrame
import Proof.Terms.NameExtension

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxHeartbeats 2000000

/-- Structural-name interning appends to both name arenas on allocation and
retains their contents on a hit. -/
theorem intern_name_arena_growth {before after key resultName}
    (run : env.Environment.intern_name before key = ok (resultName, after)) :
    ArenaExtends before.name_keys after.name_keys ∧ ArenaExtends before.names after.names := by
  unfold env.Environment.intern_name at run
  repeat' (first
    | (guard_cursor_call run verified_arena.Arena.push
       obtain ⟨_, pushed, run⟩ := bind_eq_ok run
       have growth := Levels.arena_push_extends pushed)
    | dependency_step run)
  all_goals cases Result.ok_injective run; constructor <;> first | assumption | exact .refl _

/-- Interning a string name preserves all stored term and cache readings. -/
theorem str_name_store {before after parent part resultName terms assignment}
    (arena : Terms.StoreInvariant terms before assignment)
    (run : env.Environment.str_name before parent part = ok (resultName, after)) :
    Terms.StoreInvariant terms after assignment ∧ ArenaExtends before.name_keys after.name_keys := by
  unfold env.Environment.str_name at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  have growth := (intern_name_arena_growth run).1
  exact ⟨arena.names_mono growth, growth⟩

/-- Reserved recursor naming propagates the input arena invariant and keeps the
term arena, evaluator store and structural parameter readings unchanged. -/
theorem reserved_recursor_names_loop_storage :
    ∀ iter before names results after,
      inductive.reserved_recursor_names_loop iter before names = ok (results, after) →
      after.t = before.t ∧ after.checks = before.checks ∧
        ArenaExtends before.env.name_keys after.env.name_keys := by
  partial_induct inductive.reserved_recursor_names_loop
  intro rec ih iter before names results after run
  dsimp only at run
  obtain ⟨⟨item, rest⟩, _, run⟩ := bind_eq_ok run
  cases item with
  | none => cases Result.ok_injective run; exact ⟨rfl, rfl, .refl _⟩
  | some parent =>
    obtain ⟨⟨resultName, middle⟩, naming, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    unfold env.Environment.str_name at naming
    obtain ⟨_, _, naming⟩ := bind_eq_ok naming
    have growth := (intern_name_arena_growth naming).1
    obtain ⟨terms, store, names⟩ := ih _ _ _ _ _ run
    exact ⟨terms, store, fun _ _ present => names _ _ (growth _ _ present)⟩

/-- Public reserved-name preparation preserves the whole arena invariant, node
bound and formal parameter readings supplied by the declaration input. -/
theorem reserved_recursor_names_storage {before after names results assignment params parameters}
    (arena : Terms.StoreInvariant before.t before.env assignment)
    (bound : (arenaData before.t.scope.nodes).length ≤ U32.max)
    (universes : Levels.ParamsRead before.env.name_keys params parameters)
    (run : inductive.reserved_recursor_names before names = ok (results, after)) :
    Terms.StoreInvariant after.t after.env assignment ∧
      (arenaData after.t.scope.nodes).length ≤ U32.max ∧
      Levels.ParamsRead after.env.name_keys params parameters ∧
      ReadingExtends before.t after.t before.env after.env ∧ after.checks = before.checks := by
  unfold inductive.reserved_recursor_names at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨terms, store, growth⟩ := reserved_recursor_names_loop_storage _ _ _ _ _ run
  refine ⟨by rw [terms]; exact arena.names_mono growth, by simpa only [terms] using bound,
    universes.imp (fun _ _ h => ?_), ?_, store⟩
  · obtain ⟨structuralName, reading, equal⟩ := h
    exact ⟨structuralName, reading.mono growth, equal⟩
  · exact ⟨by rw [terms]; exact .refl _, by rw [terms]; exact .refl _, growth⟩

end Kernel.Proof.Inductive
