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
    (h : env.Environment.intern_name ev key = Result.ok (n, ev')) : NamesStep ev ev' where
  kept := intern_name_kept h
  grow := intern_name_grow h
  keep := intern_name_keep h
  cells := intern_name_cells h
  keys := (intern_name_tables hnt h).2.2.2
  names := (intern_name_facts hnt h).2.1
  tables := (intern_name_tables hnt h).1
  journaled := fun _ hj => intern_name_journaled hj h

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
  refine ⟨fun i x h => h, fun i x h => h, fun i x h => ?_⟩
  simp only [av, captureArenas, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨y, hy, hx⟩ := h
  exact ⟨y, hk _ _ hy, hx⟩

theorem StorePoolEntryOK.ofNames {rows : U32 → Option env.Decl} {s : nbe.Store} (step : NamesStep inp.env ev')
    (hnt : NameTablesOK inp.env) (hrows : EnvRows inp.env rows) (entry : StorePoolEntryOK inp rows s) :
    StorePoolEntryOK { inp with env := ev' } rows s := by
  have rk : RowsKept inp.env ev' := fun _ d hd => ⟨d, by rw [lookupDeclInMap, step.kept.1]; exact hd, RowKept.refl d⟩
  have hold : ∀ {k : nbe.Known} {vs : NativeVerdicts}, HolderOK inp.t inp.env k vs → HolderOK inp.t ev' k vs :=
    fun h => HolderOK.grow h (ArenaExtends.refl _) (ArenaExtends.refl _) (IndexExtends.of_extends step.keys)
      (IndexExtends.of_extends step.names) rk
  rcases entry with ⟨gen, h, vals⟩ | ⟨tag, gen, dead, bound, h, named, readers⟩
  · exact .inl ⟨gen, hold h, vals⟩
  have hlen : arenaLen inp.env.names ≤ arenaLen ev'.names := arenaLen_le_of_extends hnt.1 step.tables.1 step.names
  -- A reader of the input's own environment moves to the grown one.
  have own : ∀ ctx, PoolEligible inp inp.env ctx → tag.generation = ctx.generation →
      tag = ctx ∧ ∃ (jobRows : U32 → Option env.Decl) (G : Ghost),
        (ev' = ev' → jobRows = rows) ∧ KnownOK ev' ctx ctx.known ∧ EnvOK inp.t ev' ctx jobRows ∧
        StoreInv (staticWorld inp.t ev' ctx ctx.known) G s ev' ∧ (∀ lid, G.locals s.context.val lid = none) := by
    intro ctx elig same
    obtain ⟨tagEq, jr, G, hr, known, env, inv, empty⟩ := readers inp.env ctx elig same
    have jrEq : jr = rows := hr rfl
    subst jrEq
    have dead' : ctx.live = false := tagEq ▸ dead
    have env' : EnvOK inp.t ev' ctx jr := env.intern step.kept step.grow step.keep step.cells
    have hX := staticWorld_extends_grow (kn := ctx.known) dead' env env' (ArenaExtends.refl _) (ArenaExtends.refl _)
      step.names step.keys (fun _ _ h => h)
    refine ⟨tagEq, jr, G, fun _ => rfl, fun slot text hm => ?_, env', ?_, empty⟩
    · rw [resolve_dead inp.env ev' ctx text dead']
      exact known slot text hm
    · refine storeInv_of_rows_extend (inv.mono_world hX fun n op hn hnew => ?_) env env' (fun _ _ h => h)
      obtain ⟨x, hx⟩ := arenaCell_of_lt env.namesWF (named n hn)
      exact (staticWorld_natOp_of_cell env.namesWF env'.namesWF ((step.names _ _ hx).trans hx.symm)).symm.trans hnew
  refine .inr ⟨tag, gen, dead, bound, hold h, fun n hn => Nat.lt_of_lt_of_le (named n hn) hlen, ?_⟩
  intro reader ctx elig same
  cases elig with
  | captured hr => exact own _ (.captured hr) same
  | queued m => exact own _ (.queued m) same
  | batch i m =>
    obtain ⟨tagEq, jr, G, _, known, env, inv, empty⟩ := readers _ _ (.batch i m) same
    refine ⟨tagEq, jr, G, fun heq => ?_, known, env, inv, empty⟩
    exact EnvRows.unique hrows env.table (by rw [heq]; exact step.kept.1)

theorem JobOf.ofNames {H : HistoryCut} {Q : List SubmittedRecord} {rows : U32 → Option env.Decl} {s : JobSlot}
    (h : JobOf H Q inp rows s) (hcr : CutReach H Q inp) (step : NamesStep inp.env ev') (hnt : NameTablesOK inp.env) :
    JobOf H Q { inp with env := ev' } rows s := by
  have dead := h.dead.1
  refine
    { h with
      known := fun i text o ht ho => by
        rw [resolve_dead inp.env ev' _ text dead]
        exact h.known i text o ht ho
      env := h.env.intern step.kept step.grow step.keep step.cells
      spell := fun text hst n => ?_ }
  change synthetic.resolve ev' s.job.context text = _ ↔ arenaCell ev'.names n.val = some text ∧ _
  rw [resolve_dead inp.env ev' _ text dead, h.spell text hst n]
  constructor
  · rintro ⟨cell, hr⟩
    exact ⟨step.names _ _ cell, hr⟩
  · rintro ⟨cell, r, hr, hdec⟩
    refine ⟨?_, r, hr, hdec⟩
    have hk := keyDenotes_of_decode (decodeName_mono index (h.preCells hcr) hdec)
    obtain ⟨k, hkc⟩ := nameKeyDenotes_cell hk
    have hlt : n.val < arenaLen inp.env.names := by
      rw [hnt.2.2.1]
      exact arenaCell_some_lt hnt.2.1 hkc
    obtain ⟨x, hx⟩ := arenaCell_of_lt hnt.1 hlt
    rw [step.names _ _ hx] at cell
    rw [hx, cell]

theorem utf8_of_string (text : String) (fits : text.toUTF8.size ≤ Usize.max) :
    strToUTF8? (stringToStr text fits) = some text := by
  apply Layered.Session.strToUTF8_of_bytes
  simp only [stringToStr, Layered.Session.bv, Layered.Session.sbv, Slice.from_val,
    List.map_map, String.toUTF8_eq_toByteArray, Layered.Check.byteArray_toList]
  exact List.map_congr_left (fun _ _ => rfl)

end Layered.Session
