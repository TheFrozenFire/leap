import Layered.Session.Names
import Layered.Session.Spelling
import LeapRefinement.Session.Declare

/-!
# Growth of an input's name tables

Interning a name key appends to the name arenas (`NamesStep.intern`); a pooled store's entry invariant (`StorePoolEntryOK.ofNames`) and a queued job's record (`JobOf.ofNames`) move to the larger tables, and the queued jobs' stored contexts resolve as before.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.SessionTheory Leap.Refinement.Fixpoint
open Leap.Refinement.Terms
open Layered.Check Layered.Nbe Layered.Nbe.Physical Layered.Terms

namespace Layered.Session

/-- What interning a key does to an environment. -/
structure NamesStep (ev ev' : env.Environment) : Prop where
  kept : DeclsKept ev ev'
  grow : NamesGrow ev ev'
  keep : NamesKeep ev ev'
  cells : NewCells ev ev'
  keys : ArenaExtends ev.name_keys ev'.name_keys
  names : ArenaExtends ev.names ev'.names
  tables : NameTablesOK ev'
  journaled : ∀ snaps, EnvJournaled ev snaps → EnvJournaled ev' snaps

theorem NamesStep.intern {ev ev' : env.Environment} {key : env.NameKey} {n : U32} (hnt : NameTablesOK ev)
    (h : env.Environment.intern_name ev key = Result.ok (n, ev')) : NamesStep ev ev' := by
  sorry

theorem EnvRows.unique {ev ev' : env.Environment} {rows rows' : U32 → Option env.Decl} (h : EnvRows ev rows)
    (h' : EnvRows ev' rows') (hd : ev'.decls = ev.decls) : rows' = rows := by
  funext n
  have a := h.map n
  have b := h'.map n
  rw [hd, a] at b
  exact (Result.ok_injective b).symm

theorem nameKeyDenotes_cell {keys : Nat → Option env.NameKey} {n : U32} {nm : Lean.Name}
    (h : NameKeyDenotes keys n nm) : ∃ k, keys n.val = some k := by
  cases h <;> exact ⟨_, ‹_›⟩

variable {inp : parse.Input} {ev' : env.Environment}

theorem capture_names (hk : ArenaExtends inp.env.name_keys ev'.name_keys) :
    CellsLe (av (captureArenas inp)) (av (captureArenas { inp with env := ev' })) := by
  sorry

theorem StorePoolEntryOK.ofNames {rows : U32 → Option env.Decl} {s : nbe.Store} (step : NamesStep inp.env ev')
    (hnt : NameTablesOK inp.env) (hrows : EnvRows inp.env rows) (entry : StorePoolEntryOK inp rows s) :
    StorePoolEntryOK { inp with env := ev' } rows s := by
  sorry

theorem JobOf.ofNames {H : HistoryCut} {Q : List SubmittedRecord} {rows : U32 → Option env.Decl} {s : JobSlot}
    (h : JobOf H Q inp rows s) (hcr : CutReach H Q inp) (step : NamesStep inp.env ev') (hnt : NameTablesOK inp.env) :
    JobOf H Q { inp with env := ev' } rows s := by
  sorry

theorem utf8_of_string (text : String) (fits : text.toUTF8.size ≤ Usize.max) :
    strToUTF8? (stringToStr text fits) = some text := by
  apply Layered.Session.strToUTF8_of_bytes
  simp only [stringToStr, Layered.Session.bv, Layered.Session.sbv, Slice.from_val,
    List.map_map, String.toUTF8_eq_toByteArray, Layered.Check.byteArray_toList]
  exact List.map_congr_left (fun _ _ => rfl)

end Layered.Session
