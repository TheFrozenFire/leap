module

public import Proof.Spec.HistorySafety

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Spec

noncomputable section

/-- Name uniqueness identifies the retained entry at a structural name,
independently of the snapshot in which it was looked up. -/
theorem installed_name_unique {history : DeclHistory}
    (unique : (history.installed.map (fun entry => entry.declaration.name)).Nodup)
    {first second : InstalledDecl} (firstMember : first ∈ history.installed)
    (secondMember : second ∈ history.installed)
    (named : first.declaration.name = second.declaration.name) : first = second := by
  exact List.inj_on_of_nodup_map unique firstMember secondMember named

/-- A checked snapshot and the unique retained history assign the same
safety flags to the declaration at a structural name. -/
theorem snapshot_flags_agree {history snapshot : DeclHistory} {terms environment handle decl constantName}
    (unique : (history.installed.map (fun entry => entry.declaration.name)).Nodup)
    (state : HistorySnapshot snapshot terms environment)
    (included : ∀ entry ∈ snapshot.installed, entry ∈ history.installed)
    (actual : lookupDecl environment handle = ok (some decl))
    (named : CNameReads environment handle constantName) :
    ∀ other ∈ history.installed, other.declaration.name = constantName →
      decl.unsafe_ = other.declaration.unsafeFlag ∧ decl.partial = other.declaration.partialFlag := by
  obtain ⟨key, entry, member, association⟩ := state.2 handle decl actual
  rcases association with ⟨_, entryName, _, _, _, _, _, _, _, unsafeFlag, partialFlag⟩
  have entryMember := included entry member
  have sameName : entry.declaration.name = constantName :=
    (key ▸ entryName).functional named
  intro other otherMember otherName
  have same := installed_name_unique unique entryMember otherMember (sameName.trans otherName.symm)
  cases same
  exact ⟨unsafeFlag, partialFlag⟩

/-- A successful guard on a snapshot lookup supplies its history evidence.
Flag agreement is derived from snapshot coverage and history name uniqueness;
it is not an additional execution or semantic premise. -/
theorem guardedUse_of_snapshot {history snapshot : DeclHistory} {terms engine after view handle levels decl constantName}
    (unique : (history.installed.map (fun entry => entry.declaration.name)).Nodup)
    (state : HistorySnapshot snapshot terms view.env)
    (included : ∀ entry ∈ snapshot.installed, entry ∈ history.installed)
    (actual : lookupDecl view.env handle = ok (some decl))
    (named : CNameReads view.env handle constantName)
    (viewCall : nbe.Engine.view engine = ok view)
    (lookup : nbe.View.decl view handle = ok (.Ok decl))
    (checked : nbe.Engine.check_constant engine handle levels = ok (.Ok (), after)) :
    Nonempty (GuardedUse history constantName) := by
  obtain ⟨key, entry, member, association⟩ := state.2 handle decl actual
  have entryMember := included entry member
  have sameName : entry.declaration.name = constantName :=
    (key ▸ association.2.1).functional named
  refine ⟨⟨⟨entry, entryMember, sameName⟩, engine, handle, levels, after, decl, view,
    viewCall, named, lookup, checked, ?_⟩⟩
  exact snapshot_flags_agree unique state included actual named

end
end Kernel.Proof.Spec
