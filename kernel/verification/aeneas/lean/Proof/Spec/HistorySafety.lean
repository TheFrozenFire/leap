module

public import Proof.Spec.History

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Spec

noncomputable section

/-- A returning monadic bind contains a returning first computation. -/
private theorem returning_bind {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (do let a ← x; f a) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k =>
    change Aeneas.Std.bind (Result.vis i k) f = ok y at h
    exact (vis_not_ok ((bind_vis i k f).symm.trans h)).elim
  | div =>
    change Aeneas.Std.bind Result.div f = ok y at h
    exact (div_not_ok ((bind_div f).symm.trans h)).elim

/-- A successful generated constant-use guard rejects both uninterpreted-entry flags. The result holds without an evaluator or typing assumption. -/
theorem check_constant_safe {engine after : nbe.Engine} {constantName levels decl view}
    (viewCall : nbe.Engine.view engine = ok view)
    (lookup : nbe.View.decl view constantName = ok (.Ok decl))
    (called : nbe.Engine.check_constant engine constantName levels = ok (.Ok (), after)) :
    decl.unsafe_ = false ∧ decl.partial = false := by
  unfold nbe.Engine.check_constant at called
  rw [viewCall, bind_ok, lookup, bind_ok] at called
  obtain ⟨arguments, _, called⟩ := returning_bind called
  dsimp only at called
  split at called
  · obtain ⟨_, _, called⟩ := returning_bind called
    obtain ⟨_, _, called⟩ := returning_bind called
    obtain ⟨_, _, called⟩ := returning_bind called
    obtain ⟨_, _, called⟩ := returning_bind called
    obtain ⟨_, _, called⟩ := returning_bind called
    obtain ⟨_, _, called⟩ := returning_bind called
    cases Result.ok_injective called
  · split at called
    · obtain ⟨_, _, called⟩ := returning_bind called
      cases Result.ok_injective called
    · split at called
      · obtain ⟨_, _, called⟩ := returning_bind called
        cases Result.ok_injective called
      · constructor <;> simp_all

/-- A checked use cannot name a flagged installed entry, including an entry whose structural name is an approved axiom. -/
theorem GuardedUse.not_flagged {history constantName} (use : GuardedUse history constantName) :
    ¬ Flagged history constantName := by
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
    {constantName} (present : Installed history constantName) (safe : ¬ Flagged history constantName)
    (approved : ApprovedDependencies history constantName)
    {dependency} (path : DependsOn history constantName dependency) : ¬ Flagged history dependency := by
  induction path with
  | refl => exact safe
  | @step n m k direct tail ih =>
    obtain ⟨use⟩ := guards n present safe approved m direct
    exact ih use.present use.not_flagged (fun dependency path => approved dependency (.step direct path))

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
      rcases List.mem_cons.mp ha with aHead | aTail
      · rcases List.mem_cons.mp hb with bHead | bTail
        · exact aHead.trans bHead.symm
        · exact (nodup.1 (List.mem_map.mpr ⟨b, bTail,
            same.symm.trans (congrArg (fun d => d.declaration.name) aHead)⟩)).elim
      · rcases List.mem_cons.mp hb with bHead | bTail
        · exact (nodup.1 (List.mem_map.mpr ⟨a, aTail,
            same.trans (congrArg (fun d => d.declaration.name) bHead)⟩)).elim
        · exact ih nodup.2 aTail bTail same
  rintro ⟨other, otherMember, same, flagged⟩
  have equal := unique installed.unique otherMember member same
  subst other
  exact safe.not_flagged flagged

/-- Successful use guards exclude flagged dependencies of a safe installed
declaration whose axiom dependencies are approved. Flagged entries and
declarations depending on forbidden axioms remain outside the clean fragment. -/
theorem HistoryInstalled.safe_dependencies {history finalState}
    (installed : HistoryInstalled history finalState) {entry}
    (member : entry ∈ history.installed) (safe : entry.declaration.Safe)
    (approved : ApprovedDependencies history entry.declaration.name)
    {dependency} (path : DependsOn history entry.declaration.name dependency) :
    ¬ Flagged history dependency :=
  installed.useGuards.dependencies ⟨entry, member, rfl⟩
    (installed.not_flagged member safe) approved path

end
end Kernel.Proof.Spec
