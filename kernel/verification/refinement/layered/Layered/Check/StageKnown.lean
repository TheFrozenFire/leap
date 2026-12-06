import Layered.Check.StageObligations
import Layered.Check.EnvGrow

/-!
# The known constants of a later stage

Two stage captures of an inductive block read their known constants as the spellings of the known texts at their
entries. Between the entries the block only adds rows, and the name map is unchanged, so a known constant of the
later stage differs from the earlier one only where its text names one of the added rows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement (arenaCell)
open Leap.Refinement.Terms Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A known constant read at a later entry that differs from the one at an earlier entry is an added row whose
display text is the constant's text. -/
theorem known_classify {E1 E3 : parse.Input} {k1 k3 : nbe.Known} {rows rows3 : U32 → Option env.Decl}
    {added : List U32}
    (hr1 : EnvRows E1.env rows) (hr3 : EnvRows E3.env rows3)
    (idle1 : E1.views.current = none)
    (localLen1 : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash E1.views.local = ok 0#usize)
    (idle3 : E3.views.current = none)
    (localLen3 : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash E3.views.local = ok 0#usize)
    (unpacked : E1.env.name_map.flat = none) (hmap : E3.env.name_map = E1.env.name_map)
    (hnt : NameTablesOK E3.env)
    (hold : ∀ n, (rows n).isSome → (rows3 n).isSome)
    (hnew : ∀ n, (rows3 n).isSome → (rows n).isSome ∨ n ∈ added)
    (hk1 : ∀ (i : Nat) text o, (knownTexts.map toStr)[i]? = some text → (knownOptions k1)[i]? = some o →
      parse.views.Input.spelling E1 text = ok o)
    (hk3 : ∀ (i : Nat) text o, (knownTexts.map toStr)[i]? = some text → (knownOptions k3)[i]? = some o →
      parse.views.Input.spelling E3 text = ok o) :
    ∀ (i : Nat) text o1 o3, (knownTexts.map toStr)[i]? = some text → (knownOptions k1)[i]? = some o1 →
      (knownOptions k3)[i]? = some o3 →
      o3 = o1 ∨ (o1 = none ∧ ∃ n ∈ added, o3 = some n ∧ arenaCell E3.env.names n.val = some text) := by
  intro i text o1 o3 ht h1 h3
  obtain ⟨o, ho⟩ := nameGet_total unpacked text
  have ho3 : nameGet E3.env text = ok o := by unfold nameGet at ho ⊢; rw [hmap]; exact ho
  have s1 := (hk1 i text o1 ht h1).symm.trans (spelling_idle_rows hr1 idle1 localLen1 ho)
  have s3 := (hk3 i text o3 ht h3).symm.trans (spelling_idle_rows hr3 idle3 localLen3 ho3)
  cases Result.ok_injective s1
  cases Result.ok_injective s3
  cases o with
  | none => exact .inl rfl
  | some n =>
    simp only [Option.bind_some]
    by_cases h : (rows n).isSome
    · simp [h, hold n h]
    · by_cases h3' : (rows3 n).isSome
      · refine .inr ⟨by simp [h], n, (hnew n h3').resolve_left h, by simp [h3'], ?_⟩
        exact hnt.2.2.2.2.2.1 text n ho3
      · simp [h, h3']

/-- At an entry whose cache is clean, a known constant names a present row. -/
theorem known_slot_present {inp : parse.Input} {rows : U32 → Option env.Decl}
    (cache : CachedContextOK inp) (hreset : inp.context_reset = false)
    (hsrc : inp.context_source = (inp.env.synthetic_installs, inp.views.current, inp.views.generation))
    (hr : EnvRows inp.env rows) (idle : inp.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.local = ok 0#usize)
    (unpacked : inp.env.name_map.flat = none) :
    ∀ (i : Nat) (text : Str) (m : U32), (knownTexts.map toStr)[i]? = some text →
      (knownOptions inp.context.known)[i]? = some (some m) →
      nameGet inp.env text = Result.ok (some m) ∧ (rows m).isSome := by
  intro i text m htext hi
  obtain ⟨K, hK, rfl⟩ : ∃ K, knownTexts[i]? = some K ∧ toStr K = text := by
    simp only [List.getElem?_map, Option.map_eq_some_iff] at htext
    exact htext
  have hKm : K ∈ knownTexts := List.mem_of_getElem? hK
  have hres := cache.1 i (toStr K) (some m) htext hi
  obtain ⟨o, ho⟩ := nameGet_total unpacked (toStr K)
  have hsp := spelling_idle_rows hr idle localLen ho
  have hres' := cache.2.2.2 hreset hsrc (toStr K) (known_spelling (List.mem_map_of_mem hKm)) _ hsp
  rw [hres] at hres'
  have hsome := Result.ok_injective hres'
  cases o with
  | none => simp at hsome
  | some n =>
    simp only [Option.bind_some] at hsome
    by_cases hn : (rows n).isSome
    · simp only [hn, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome
      exact ⟨ho, hn⟩
    · simp [hn] at hsome

/-- A known constant that is empty at a clean entry names no spelled declaration of the environment the entry's
rows extend. -/
theorem unspelled_of_slot_none {E1 : parse.Input} {ev0 : env.Environment} {rows0 rows1 : U32 → Option env.Decl}
    {k1 : nbe.Known} {i : Nat} {nm : Lean.Name}
    (hk1 : ∀ (i : Nat) text o, (knownTexts.map toStr)[i]? = some text → (knownOptions k1)[i]? = some o →
      parse.views.Input.spelling E1 text = ok o)
    (hi : (knownOptions k1)[i]? = some none) (ht : (knownTexts.map toStr)[i]? = some (toStr (nm.toStringWithSep "." false)))
    (hr0 : EnvRows ev0 rows0) (hr1 : EnvRows E1.env rows1) (hsub : ∀ n, (rows0 n).isSome → (rows1 n).isSome)
    (hget : nameGet E1.env (toStr (nm.toStringWithSep "." false)) = nameGet ev0 (toStr (nm.toStringWithSep "." false)))
    (idle1 : E1.views.current = none)
    (localLen1 : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash E1.views.local = ok 0#usize) :
    ¬ Spelled ev0 nm := by
  rintro ⟨n, d, hn, -, hd⟩
  have hrow0 : rows0 n = some d := by
    have := hr0.map n
    rw [hd] at this
    exact (Result.ok_injective this).symm
  have hrow1 := hsub n (by rw [hrow0]; rfl)
  have hsp := spelling_idle_rows hr1 idle1 localLen1 (hget.trans hn)
  rw [hk1 i _ none ht hi] at hsp
  have := Result.ok_injective hsp
  simp [hrow1] at this

/-- At an entry whose cache is clean, each known constant is the spelling of its text. -/
theorem known_spellings {inp : parse.Input} {rows : U32 → Option env.Decl}
    (cache : CachedContextOK inp) (hreset : inp.context_reset = false)
    (hsrc : inp.context_source = (inp.env.synthetic_installs, inp.views.current, inp.views.generation))
    (hr : EnvRows inp.env rows) (idle : inp.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.local = ok 0#usize)
    (unpacked : inp.env.name_map.flat = none) :
    ∀ (i : Nat) (text : Str) (o : Option U32), (knownTexts.map toStr)[i]? = some text →
      (knownOptions inp.context.known)[i]? = some o → parse.views.Input.spelling inp text = ok o := by
  intro i text o htext hi
  obtain ⟨K, hK, rfl⟩ : ∃ K, knownTexts[i]? = some K ∧ toStr K = text := by
    simp only [List.getElem?_map, Option.map_eq_some_iff] at htext
    exact htext
  have hKm : K ∈ knownTexts := List.mem_of_getElem? hK
  have hres := cache.1 i (toStr K) o htext hi
  obtain ⟨o', ho⟩ := nameGet_total unpacked (toStr K)
  have hsp := spelling_idle_rows hr idle localLen ho
  have hres' := cache.2.2.2 hreset hsrc (toStr K) (known_spelling (List.mem_map_of_mem hKm)) _ hsp
  rw [hres] at hres'
  rw [hsp]
  exact hres'.symm

/-- The known constants a package capture records are the spellings of their texts at the input it hands on. -/
theorem PackageCapture.spellings {entry : parse.Input} (p : PackageCapture entry) (T : CacheTracked entry)
    {rows : U32 → Option env.Decl} (hr : EnvRows p.taken.env rows) :
    ∀ (i : Nat) (text : Str) (o : Option U32), (knownTexts.map toStr)[i]? = some text →
      (knownOptions p.ctx.known)[i]? = some o → parse.views.Input.spelling p.taken text = ok o := by
  intro i text o ht hi
  rw [← p.takenFields.1] at hi
  obtain ⟨hreset, hsrc, cache'⟩ := input_context_cached T.cached p.capture
  obtain ⟨shape, -⟩ := input_context_progress p.capture
  obtain ⟨_, _, _, htk, _⟩ := package_store_fields p.selectStore
  have he : p.captured.env = entry.env := by rw [shape]
  have hv : p.captured.views = entry.views := by rw [shape]
  rw [htk] at hi hr ⊢
  exact known_spellings cache' hreset hsrc hr (by rw [hv]; exact T.idle) (by rw [hv]; exact T.localLen)
    (by rw [he]; exact T.flat) i text o ht hi

/-- A known constant that is the spelling of its text at an idle input names a present row. -/
theorem slot_of_spelling {inp : parse.Input} {rows : U32 → Option env.Decl} {k : nbe.Known}
    (hr : EnvRows inp.env rows) (idle : inp.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.local = ok 0#usize)
    (unpacked : inp.env.name_map.flat = none)
    (hk : ∀ (i : Nat) (text : Str) (o : Option U32), (knownTexts.map toStr)[i]? = some text →
      (knownOptions k)[i]? = some o → parse.views.Input.spelling inp text = ok o) :
    ∀ (i : Nat) (text : Str) (m : U32), (knownTexts.map toStr)[i]? = some text →
      (knownOptions k)[i]? = some (some m) → nameGet inp.env text = Result.ok (some m) ∧ (rows m).isSome := by
  intro i text m ht hi
  obtain ⟨o, ho⟩ := nameGet_total unpacked text
  have h := (hk i text (some m) ht hi).symm.trans (spelling_idle_rows hr idle localLen ho)
  have h' := Result.ok_injective h
  cases o with
  | none => simp at h'
  | some n =>
    simp only [Option.bind_some] at h'
    by_cases hn : (rows n).isSome
    · simp only [hn, ↓reduceIte, Option.some.injEq] at h'
      subst h'
      exact ⟨ho, hn⟩
    · simp [hn] at h'

/-- The heads resolved at an earlier stage stay resolved at a later stage whose known constants only fill empty
slots. -/
theorem headsKept_of_classify {ev1 ev3 : env.Environment} {ctx1 ctx3 : synthetic.Context} {k1 k3 : nbe.Known}
    {added : List U32} {names : Nat → Option Str}
    (hR1 : KnownResolutions ev1 ctx1 k1) (hR3 : KnownResolutions ev3 ctx3 k3)
    (hcls : ∀ (i : Nat) text o1 o3, (knownTexts.map toStr)[i]? = some text → (knownOptions k1)[i]? = some o1 →
      (knownOptions k3)[i]? = some o3 →
      o3 = o1 ∨ (o1 = none ∧ ∃ n ∈ added, o3 = some n ∧ names n.val = some text)) :
    HeadsKept ev1 ctx1 ev3 ctx3 := by
  intro text htext m hres
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem htext
  have hlen : (knownOptions k1).length = (knownTexts.map toStr).length := by simp [knownOptions, knownTexts]
  have hlen3 : (knownOptions k3).length = (knownTexts.map toStr).length := by simp [knownOptions, knownTexts]
  have ht : (knownTexts.map toStr)[i]? = some ((knownTexts.map toStr)[i]'hi) := List.getElem?_eq_getElem hi
  have h1 : (knownOptions k1)[i]? = some ((knownOptions k1)[i]'(by omega)) := List.getElem?_eq_getElem _
  have h3 : (knownOptions k3)[i]? = some ((knownOptions k3)[i]'(by omega)) := List.getElem?_eq_getElem _
  have e1 := hR1 i _ _ ht h1
  rw [hres] at e1
  have e1' := Result.ok_injective e1
  rcases hcls i _ _ _ ht h1 h3 with h | ⟨h, -⟩
  · rw [hR3 i _ _ ht h3, h, ← e1']
  · rw [h] at e1'
    cases e1'

/-- The world of a later stage's engine read at the earlier stage's known constants extends the earlier stage's
world, when the later stage's environment gains rows over the same names and its known constants only fill empty
slots. -/
theorem engineWorld_extends_known {M F : nbe.Engine} {rows rows' : U32 → Option env.Decl}
    {added : List U32} {names : Nat → Option Str}
    (hxN : ArenaExtends M.t.scope.nodes F.t.scope.nodes) (hxL : ArenaExtends M.t.u.levels F.t.u.levels)
    (hE : EnvRows M.env rows) (hE' : EnvRows F.env rows') (hsub : ∀ n d, rows n = some d → rows' n = some d)
    (hnames : F.env.names = M.env.names) (hkeys : F.env.name_keys = M.env.name_keys)
    (hR1 : KnownResolutions M.env M.context M.known) (hR3 : KnownResolutions F.env F.context F.known)
    (hcls : ∀ (i : Nat) text o1 o3, (knownTexts.map toStr)[i]? = some text →
      (knownOptions M.known)[i]? = some o1 → (knownOptions F.known)[i]? = some o3 →
      o3 = o1 ∨ (o1 = none ∧ ∃ n ∈ added, o3 = some n ∧ names n.val = some text))
    (hkept : RowsKept M.env F.env) :
    WorldExtends (engineWorld M) (engineWorld { F with known := M.known }) :=
  engineWorld_extends_rows (F := { F with known := M.known }) hxN hxL hE hE' hsub hnames rfl
    (fun n h => NativeMatch.grow hxN hxL (by rw [hkeys]; exact IndexExtends.refl _)
      (by rw [hnames]; exact IndexExtends.refl _) (headsKept_of_classify hR1 hR3 hcls) hkept h)

end Layered.Check
