import Layered.Check.PackageContext
import Layered.Check.EnvInsert
import Layered.Check.NativeFrame
import Layered.Check.InternName

/-!
# The spelling cache across row writes

`SpellTrack` follows the rows with spelling names written since a capture: every spelling text keeps its name, and the row of every other spelling slot is present exactly when it was. A captured (non-live) context resolves without reading the environment, so it still resolves every spelling as the input does (`SpellTrack.cached`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement

namespace Layered.Check

/-- At a captured (non-live) context a resolution reads only the context's slots, not the environment. -/
theorem resolve_nonlive_env {ev ev' : env.Environment} {ctx : synthetic.Context} (hl : ctx.live = false)
    (text : Str) : synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
  unfold synthetic.resolve
  simp only [hl, Bool.false_eq_true, ↓reduceIte]

/-- A name that is not a spelling has a text that is not a kernel spelling. -/
theorem is_spelling_false {ev : env.Environment} {n : U32} (h : synthetic.is_spelling ev n = Result.ok false) :
    ∀ text, arenaCell ev.names n.val = some text → ¬ SpellingText text := by
  sorry

/-- Under idle views a spelling is the named row when it is present. -/
theorem spelling_idle_rows {inp : parse.Input} {rows : U32 → Option env.Decl} (hr : EnvRows inp.env rows)
    (idle : inp.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.local = Result.ok 0#usize)
    {text : Str} {o : Option U32} (hn : nameGet inp.env text = Result.ok o) :
    parse.views.Input.spelling inp text = Result.ok (o.bind fun n => if (rows n).isSome then some n else none) := by
  sorry

theorem nodup_u32_length {N : List U32} (h : N.Nodup) : N.length ≤ 2 ^ 32 := by
  have hm : (N.map (·.val)).Nodup := h.map (fun a b hab => UScalar.eq_of_val_eq hab)
  have hs : N.map (·.val) ⊆ List.range (2 ^ 32) := fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (by have := a.hBounds; simpa using this)
  simpa using (List.subperm_of_subset hm hs).length_le

/-- Since a capture at `e0` with rows `rows0`, the environment `e` with rows `rows` wrote the rows `N` with
spelling names: the spelling texts name the same slots, and the row of every other spelling slot is present
exactly when it was. -/
structure SpellTrack (e0 e : env.Environment) (rows0 rows : U32 → Option env.Decl) (N : List U32) : Prop where
  nodup : N.Nodup
  present : ∀ n ∈ N, (rows n).isSome
  names : ∀ text, SpellingText text → nameGet e text = nameGet e0 text
  rows : ∀ text n, SpellingText text → nameGet e0 text = Result.ok (some n) → n ∉ N →
    (rows n).isSome = (rows0 n).isSome

theorem SpellTrack.refl (e : env.Environment) (rows : U32 → Option env.Decl) : SpellTrack e e rows rows ([] : List _) := by
  sorry

/-- Writing a row keeps the track, adding the row when its name has a spelling. -/
theorem SpellTrack.insert {e0 e e' : env.Environment} {rows0 rows : U32 → Option env.Decl} {N : List U32}
    {d : env.Decl} (T : SpellTrack e0 e rows0 rows N) (hr : EnvRows e rows) (hnt : NameTablesOK e)
    (hi : env.Environment.insert e d = Result.ok (.Ok (), e')) :
    ∃ N', SpellTrack e0 e' rows0 (Function.update rows d.name (some d)) N' := by
  sorry

/-- A step that writes no row and keeps the spelling texts' slots keeps the track. -/
theorem SpellTrack.keep {e0 e e' : env.Environment} {rows0 rows : U32 → Option env.Decl} {N : List U32}
    (T : SpellTrack e0 e rows0 rows N)
    (hnames : ∀ text, SpellingText text → nameGet e' text = nameGet e text) :
    SpellTrack e0 e' rows0 rows N :=
  ⟨T.nodup, T.present, fun text h => (hnames text h).trans (T.names text h), T.rows⟩

/-- A step that keeps which rows are present keeps the track. -/
theorem SpellTrack.rowsPresent {e0 e : env.Environment} {rows0 rows rows' : U32 → Option env.Decl} {N : List U32}
    (T : SpellTrack e0 e rows0 rows N) (hp : ∀ n, (rows' n).isSome = (rows n).isSome) :
    SpellTrack e0 e rows0 rows' N := by
  sorry

/-- At an input whose context, views, source and generations are those of a fresh capture, a tracked
environment keeps the cache clean. -/
theorem SpellTrack.cached {cap inp : parse.Input} {rows0 rows : U32 → Option env.Decl} {N : List U32}
    (T : SpellTrack cap.env inp.env rows0 rows N) (hr0 : EnvRows cap.env rows0) (hr : EnvRows inp.env rows)
    (cache : CachedContextOK cap) (unpacked : cap.env.name_map.flat = none)
    (hctx : inp.context = cap.context) (hv : inp.views = cap.views) (hgen : inp.generations = cap.generations) :
    CachedContextOK inp := by
  sorry

/-- The cached context of `inp` is the one captured fresh at `cap`, and since then the environment only
wrote tracked rows. -/
structure CacheTrack (cap inp : parse.Input) : Prop where
  cache : CachedContextOK cap
  route : SpellingRouteTotal cap
  unpacked : cap.env.name_map.flat = none
  track : ∃ rows0 rows N, EnvRows cap.env rows0 ∧ EnvRows inp.env rows ∧ SpellTrack cap.env inp.env rows0 rows N
  tables : NameTablesOK inp.env
  flat : inp.env.name_map.flat = none
  context : inp.context = cap.context
  views : inp.views = cap.views
  generations : inp.generations = cap.generations

theorem CacheTrack.cached {cap inp : parse.Input} (T : CacheTrack cap inp) : CachedContextOK inp := by
  obtain ⟨rows0, rows, N, hr0, hr, S⟩ := T.track
  exact S.cached hr0 hr T.cache T.unpacked T.context T.views T.generations

/-- A fresh capture starts a track at itself. -/
theorem CacheTrack.start {inp : parse.Input} {rows : U32 → Option env.Decl} (cache : CachedContextOK inp)
    (route : SpellingRouteTotal inp)
    (unpacked : inp.env.name_map.flat = none) (hr : EnvRows inp.env rows) (hnt : NameTablesOK inp.env) :
    CacheTrack inp inp :=
  ⟨cache, route, unpacked, ⟨rows, rows, [], hr, hr, SpellTrack.refl _ _⟩, hnt, unpacked, rfl, rfl, rfl⟩

/-- Refreshing the context of a tracked input starts a track at its output. -/
theorem CacheTrack.refresh {cap inp out : parse.Input} {force : Bool} (T : CacheTrack cap inp)
    (built : ContextBuilt inp) (h : parse.views.Input.refresh_context inp force = Result.ok out) :
    CacheTrack out out := by
  sorry

/-- A step that keeps the environment and the context fields keeps the track. -/
theorem CacheTrack.congr {cap inp inp' : parse.Input} (T : CacheTrack cap inp) (he : inp'.env = inp.env)
    (hc : inp'.context = inp.context) (hv : inp'.views = inp.views) (hg : inp'.generations = inp.generations) :
    CacheTrack cap inp' := by
  sorry

/-- Writing a row keeps the track. -/
theorem CacheTrack.insert {cap inp : parse.Input} {d : env.Decl} {e : env.Environment} (T : CacheTrack cap inp)
    (hi : env.Environment.insert inp.env d = Result.ok (.Ok (), e)) : CacheTrack cap { inp with env := e } := by
  sorry

/-- A row write, refused or not, keeps the track. -/
theorem CacheTrack.insertAny {cap inp : parse.Input} {d : env.Decl} {e : env.Environment}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} (T : CacheTrack cap inp)
    (hi : env.Environment.insert inp.env d = Result.ok (r, e)) : CacheTrack cap { inp with env := e } := by
  cases r with
  | Ok u => cases u; exact T.insert hi
  | Err x => rw [env_insert_err hi]; exact T

end Layered.Check
