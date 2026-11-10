import Proof.Spec.History
import Proof.Fixpoint

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Spec

noncomputable section

/-- A successful generated constant-use guard rejects both uninterpreted-entry flags. The result holds without an evaluator or typing assumption. -/
theorem check_constant_safe {engine after : nbe.Engine} {name levels decl view}
    (viewCall : nbe.Engine.view engine = ok view)
    (lookup : nbe.View.decl view name = ok (.Ok decl))
    (called : nbe.Engine.check_constant engine name levels = ok (.Ok (), after)) :
    decl.unsafe_ = false ∧ decl.partial = false := by
  unfold nbe.Engine.check_constant at called
  rw [viewCall, bind_ok, lookup, bind_ok] at called
  repeat' (first
    | dsimp! (config := {zeta := true, iota := true, proj := true}) only at called
    | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at called
    | split at called
    | (guard_cursor_bind called
       have step := bind_eq_ok called
       clear called
       obtain ⟨value, equation, called⟩ := step))
  all_goals cases Result.ok_injective called
  all_goals constructor <;> simp_all

/-- A checked use cannot name a flagged installed entry, including an entry whose structural name is an approved axiom. -/
theorem GuardedUse.not_flagged {history name} (use : GuardedUse history name) :
    ¬ Flagged history name := by
  have safe := check_constant_safe use.viewCall use.lookup use.checked
  rintro ⟨entry, member, named, bad⟩
  have flags := use.flags entry member named
  rcases bad with bad | bad
  · rw [← flags.1, safe.1] at bad
    cases bad
  · rw [← flags.2, safe.2] at bad
    cases bad

/-- Safety established for each direct use propagates through the entire dependency cone. -/
theorem HistoryUseGuards.dependencies {history} (guards : HistoryUseGuards history)
    {name} (present : Installed history name) (safe : ¬ Flagged history name)
    {dependency} (path : DependsOn history name dependency) : ¬ Flagged history dependency := by
  induction path with
  | refl => exact safe
  | @step n m k direct tail ih =>
    obtain ⟨use⟩ := guards n present safe m direct
    exact ih use.present use.not_flagged

/-- An individual safe retained declaration identifies a safe installed name under history name uniqueness. -/
theorem HistoryInstalled.not_flagged {history finalState}
    (installed : HistoryInstalled history finalState) {entry}
    (member : entry ∈ history.installed) (safe : entry.declaration.Safe) :
    ¬ Flagged history entry.declaration.name := by
  have unique : ∀ {xs : List InstalledDecl}, (xs.map (fun d => d.declaration.name)).Nodup →
      ∀ {a b}, a ∈ xs → b ∈ xs → a.declaration.name = b.declaration.name → a = b := by
    intro xs
    induction xs with
    | nil => simp
    | cons head tail ih =>
      intro nodup a b ha hb same
      simp only [List.map_cons, List.nodup_cons] at nodup
      rcases List.mem_cons.mp ha with rfl | ha <;>
        rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · exact (nodup.1 (List.mem_map.mpr ⟨b, hb, same.symm⟩)).elim
      · exact (nodup.1 (List.mem_map.mpr ⟨a, ha, same⟩)).elim
      · exact ih nodup.2 ha hb same
  rintro ⟨other, otherMember, same, flagged⟩
  have equal := unique installed.unique otherMember member same
  subst other
  exact safe.not_flagged flagged

/-- The use-guard invariant makes the flagged-dependency exclusion vacuous for a safe installed declaration. Flagged entries themselves remain excluded. -/
theorem HistoryInstalled.safe_dependencies {history finalState}
    (installed : HistoryInstalled history finalState) {entry}
    (member : entry ∈ history.installed) (safe : entry.declaration.Safe)
    {dependency} (path : DependsOn history entry.declaration.name dependency) :
    ¬ Flagged history dependency :=
  installed.useGuards.dependencies ⟨entry, member, rfl⟩
    (installed.not_flagged member safe) path

end
end Kernel.Proof.Spec
