import Proof.Spec.HistoryGuardReadings
import Proof.Nbe.CheckedUses
import Proof.Nbe.FullCheckTemplate
import Proof.Nbe.Contracts

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.ModelConstruction
open Nbe

/-- A safe declaration lookup in a checking snapshot cannot correspond to a
flagged entry in the unique retained history. This uses actual lookup flags,
not a cleanliness or dependency-guard premise. -/
theorem snapshot_safe_not_flagged {history snapshot : Spec.DeclHistory} {terms environment raw handle nm}
    (unique : (history.installed.map (fun entry => entry.declaration.name)).Nodup)
    (state : Spec.HistorySnapshot snapshot terms environment)
    (included : ∀ entry ∈ snapshot.installed, entry ∈ history.installed)
    (lookup : Spec.lookupDecl environment handle = ok (some raw))
    (named : Spec.CNameReads environment handle nm)
    (safe : raw.unsafe_ = false ∧ raw.partial = false) : ¬ Spec.Flagged history nm := by
  rintro ⟨entry, member, entryName, flagged⟩
  have flags := Spec.snapshot_flags_agree unique state included lookup named entry member entryName
  rcases flagged with unsafeFlag | partialFlag
  · rw [← flags.1, safe.1] at unsafeFlag
    cases unsafeFlag
  · rw [← flags.2, safe.2] at partialFlag
    cases partialFlag

/-- Full inference's explicit constant-use evidence reaches the exact entry
read from the retained history, including constants in erased arguments and
annotations. The flags agree through the source snapshot's world reading. -/
theorem checked_constant_not_flagged {history snapshot : Spec.DeclHistory}
    {W names engine handle term nm frame captured result}
    (unique : (history.installed.map (fun entry => entry.declaration.name)).Nodup)
    (state : Spec.HistorySnapshot snapshot engine.t engine.env)
    (included : ∀ entry ∈ snapshot.installed, entry ∈ history.installed)
    (world : StructuralWorldMatches W names engine)
    (named : Spec.CNameReads engine.env handle nm)
    (occurs : ConstOccurs W term handle)
    (checked : Derives W frame (.infer .full captured term result)) :
    ¬ Spec.Flagged history nm := by
  obtain ⟨info, present, safe⟩ := infer_full_constants_safe occurs checked
  rcases world.decls handle with ⟨raw, actual, lookup, found, reading⟩ | ⟨_, absent⟩
  · cases Option.some.inj (present.symm.trans found)
    exact snapshot_safe_not_flagged unique state included lookup named
      ⟨reading.unsafe_ ▸ safe.1, reading.partial_ ▸ safe.2⟩
  · rw [present] at absent
    cases absent

/-- A retained full-check template provides the same flag exclusion as its
original full inference, without changing its source world or representative. -/
theorem checked_template_constant_not_flagged {history snapshot : Spec.DeclHistory}
    {W names engine parameters handle term nm}
    (unique : (history.installed.map (fun entry => entry.declaration.name)).Nodup)
    (state : Spec.HistorySnapshot snapshot engine.t engine.env)
    (included : ∀ entry ∈ snapshot.installed, entry ∈ history.installed)
    (world : StructuralWorldMatches W names engine)
    (named : Spec.CNameReads engine.env handle nm)
    (occurs : ConstOccurs W term handle)
    (checked : FullCheckTemplate W parameters term) : ¬ Spec.Flagged history nm := by
  obtain ⟨frame, result, _, derived⟩ := checked
  exact checked_constant_not_flagged unique state included world named occurs derived

end Kernel.Proof.ModelConstruction
