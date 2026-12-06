import Layered.Check.ValidateTrack
import Layered.Check.StageObligations

/-!
# The literal support's spellings across an inductive block

The names a literal's support needs are among the kernel's fixed spellings, and a tracked cache keeps every fixed
spelling's lookup. So a step that keeps those lookups, extends the name keys and keeps the rows keeps the literal
support spelled.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

theorem strLit_spellingStrings : ∀ nm ∈ strLitNames, nm.toStringWithSep "." false ∈ spellingStrings := by
  decide

/-- The text of each literal support name is a fixed spelling. -/
theorem strLit_spellingText {nm : Lean.Name} (h : nm ∈ strLitNames) :
    SpellingText (toStr (nm.toStringWithSep "." false)) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (strLit_spellingStrings nm h)
  refine ⟨i, ?_⟩
  rw [spellings_val, List.getElem?_map, hi]
  rfl

/-- A literal support name stays spelled across a step that keeps the fixed spellings' lookups, extends the name keys
and keeps every row present. -/
theorem Spelled.of_spellings {ev ev' : env.Environment} {nm : Lean.Name} (hnm : nm ∈ strLitNames)
    (hnames : ∀ text, SpellingText text → nameGet ev' text = nameGet ev text)
    (keys : ArenaExtends ev.name_keys ev'.name_keys)
    (rows : ∀ n d, lookupDeclInMap ev.decls n = Result.ok (some d) →
      ∃ d', lookupDeclInMap ev'.decls n = Result.ok (some d'))
    (sp : Spelled ev nm) : Spelled ev' nm := by
  obtain ⟨n, d, get, den, row⟩ := sp
  obtain ⟨d', row'⟩ := rows n d row
  have den' : NameKeyDenotes (arenaCell ev'.name_keys) n nm := by
    clear get row row' hnm
    induction den with
    | root hk => exact .root (keys _ _ hk)
    | str hk hu _ ih => exact .str (keys _ _ hk) hu ih
    | num hk _ ih => exact .num (keys _ _ hk) ih
  exact ⟨n, d', (hnames _ (strLit_spellingText hnm)).trans get, den', row'⟩

end Layered.Check
