import Layered.Check.PackageContext
import Layered.Check.EnvInsert
import Layered.Check.NativeFrame
import Layered.Check.InternName

/-!
# The spelling cache across row writes

A row write whose name has a kernel spelling bumps the environment's synthetic install counter (`Environment::insert_arc`, `env.rs:632-645`); no other row write changes a spelling. `SpellTrack` follows the rows with spelling names written since a capture: the counter has moved by their number, and every other spelling text keeps its spelling. There are fewer such rows than the counter's range, so a counter at its captured value means no spelling changed, and the captured context still resolves every spelling (`SpellTrack.cached`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement

namespace Layered.Check

/-- At a captured (non-live) context a resolution reads only the context's slots, not the environment. -/
theorem resolve_nonlive_env {ev ev' : env.Environment} {ctx : synthetic.Context} (hl : ctx.live = false)
    (text : Str) : synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
  unfold synthetic.resolve
  simp only [hl, Bool.false_eq_true, ↓reduceIte]

theorem decls_mut_back_installs {ev : env.Environment} {m : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {back : storage.Map U32 (alloc.sync.Arc env.Decl) → env.Environment}
    (h : env.Environment.decls_mut ev = ok (m, back)) (m' : storage.Map U32 (alloc.sync.Arc env.Decl)) :
    (back m').synthetic_installs = ev.synthetic_installs := by
  unfold env.Environment.decls_mut at h
  obtain ⟨⟨i, i1⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨m0, mb⟩, hmm, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rfl

theorem env_put_installs {ev ev' : env.Environment} {d : alloc.sync.Arc env.Decl}
    (h : env.Environment.put ev d = ok ev') : ev'.synthetic_installs = ev.synthetic_installs := by
  unfold env.Environment.put at h
  split at h
  · obtain ⟨⟨m1, back⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨m2, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact decls_mut_back_installs hdm m2
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨m1, back⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨m2, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact decls_mut_back_installs hdm m2

/-- A name that is not a spelling has a text that is not a kernel spelling. -/
theorem is_spelling_false {ev : env.Environment} {n : U32} (h : synthetic.is_spelling ev n = ok false) :
    ∀ text, arenaCell ev.names n.val = some text → ¬ SpellingText text := by
  intro text hc hs
  have hcv : (UScalar.cast .Usize n).val = n.val := by simp
  unfold synthetic.is_spelling at h
  simp only [env.Environment.impl.names, lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  rw [← hcv, arena_cell_try_get, ho] at hc
  cases Result.ok_injective hc
  simp only [core.option.Option.is_some_and,
    synthetic.is_spelling.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ArcStrBool.call_once, lift,
    alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨i, hi, -⟩ := spelling_position hs
  rw [hi] at h
  simp [core.option.Option.is_some] at h

/-- A written row bumps the install counter, unless its name is not a spelling. -/
theorem env_insert_installs {ev ev' : env.Environment} {d : env.Decl}
    (hi : env.Environment.insert ev d = ok (.Ok (), ev')) :
    ev'.synthetic_installs.val = (ev.synthetic_installs.val + 1) % 2 ^ 64 ∨
    ((∀ text, arenaCell ev.names d.name.val = some text → ¬ SpellingText text) ∧
      ev'.synthetic_installs = ev.synthetic_installs) := by
  unfold env.Environment.insert env.Environment.insert_arc at hi
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] at hi
  split at hi
  · obtain ⟨_, _, hi⟩ := bind_eq_ok hi
    cases (Prod.mk.inj (Result.ok_injective hi)).1
  obtain ⟨b, _, hi⟩ := bind_eq_ok hi
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hi
    obtain ⟨sp, hsp, hi⟩ := bind_eq_ok hi
    cases sp
    · simp only [Bool.false_eq_true, ↓reduceIte] at hi
      obtain ⟨ev1, hpu, hi⟩ := bind_eq_ok hi
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hi)
      exact .inr ⟨is_spelling_false hsp, env_put_installs hpu⟩
    · simp only [↓reduceIte] at hi
      obtain ⟨ev1, hpu, hi⟩ := bind_eq_ok hi
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hi)
      refine .inl ?_
      rw [env_put_installs hpu]
      change (U64.wrapping_add ev.synthetic_installs 1#u64).val = _
      rw [U64.wrapping_add_val_eq, show UScalar.size UScalarTy.U64 = 2 ^ 64 by simp [U64.size, U64.numBits]]
      rfl
  · simp only [↓reduceIte] at hi
    iterate 6 obtain ⟨_, _, hi⟩ := bind_eq_ok hi
    cases (Prod.mk.inj (Result.ok_injective hi)).1

/-- Under idle views a spelling is the named row when it is present. -/
theorem spelling_idle_rows {inp : parse.Input} {rows : U32 → Option env.Decl} (hr : EnvRows inp.env rows)
    (idle : inp.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.local = ok 0#usize)
    {text : Str} {o : Option U32} (hn : nameGet inp.env text = ok o) :
    parse.views.Input.spelling inp text = ok (o.bind fun n => if (rows n).isSome then some n else none) := by
  unfold parse.views.Input.spelling
  simp only [env.Environment.impl.name_map, bind_ok]
  rw [show storage.Map.get _ _ _ _ _ _ _ _ _ = ok o from hn, bind_ok]
  cases o with
  | none => rfl
  | some val =>
    simp only [parse.views.Input.visible_constant, localLen, bind_ok, ↓reduceIte,
      env.Environment.impl.decls, storage.Map.contains_key, alloc.sync.Arc.deref]
    have row := hr.map val
    unfold lookupDeclInMap at row
    rw [row, bind_ok]
    cases hrv : rows val <;> simp [hrv, parse.views.ModuleViews.visible, idle, core.bool.Bool.then_some]

theorem nodup_u32_length {N : List U32} (h : N.Nodup) : N.length ≤ 2 ^ 32 := by
  have hm : (N.map (·.val)).Nodup := h.map (fun a b hab => UScalar.eq_of_val_eq hab)
  have hs : N.map (·.val) ⊆ List.range (2 ^ 32) := fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (by have := a.hBounds; simpa using this)
  simpa using (List.subperm_of_subset hm hs).length_le

/-- Since a capture at `e0` with rows `rows0`, the environment `e` with rows `rows` wrote the rows `N` with
spelling names: the install counter moved by their number, the spelling texts name the same slots, and the
row of every other spelling slot is present exactly when it was. -/
structure SpellTrack (e0 e : env.Environment) (rows0 rows : U32 → Option env.Decl) (N : List U32) : Prop where
  nodup : N.Nodup
  present : ∀ n ∈ N, (rows n).isSome
  installs : e.synthetic_installs.val = (e0.synthetic_installs.val + N.length) % 2 ^ 64
  names : ∀ text, SpellingText text → nameGet e text = nameGet e0 text
  rows : ∀ text n, SpellingText text → nameGet e0 text = ok (some n) → n ∉ N →
    (rows n).isSome = (rows0 n).isSome

theorem SpellTrack.refl (e : env.Environment) (rows : U32 → Option env.Decl) : SpellTrack e e rows rows [] :=
  ⟨List.nodup_nil, (fun _ h => nomatch h),
    by rw [List.length_nil, Nat.add_zero, Nat.mod_eq_of_lt (by simpa using e.synthetic_installs.hBounds)],
    (fun _ _ => rfl), (fun _ _ _ _ _ => rfl)⟩

/-- Writing a row keeps the track, adding the row when its name has a spelling. -/
theorem SpellTrack.insert {e0 e e' : env.Environment} {rows0 rows : U32 → Option env.Decl} {N : List U32}
    {d : env.Decl} (T : SpellTrack e0 e rows0 rows N) (hr : EnvRows e rows) (hnt : NameTablesOK e)
    (hi : env.Environment.insert e d = ok (.Ok (), e')) :
    ∃ N', SpellTrack e0 e' rows0 (Function.update rows d.name (some d)) N' := by
  obtain ⟨hnone, -, -, hm, -, -⟩ := env_insert_rows hr hi
  have hng : ∀ text, nameGet e' text = nameGet e text := fun text => by unfold nameGet; rw [hm]
  have hupd : ∀ n, n ≠ d.name → (Function.update rows d.name (some d) n).isSome = (rows n).isSome :=
    fun n hn => by rw [Function.update_of_ne hn]
  have hnotin : d.name ∉ N := fun hm' => by have := T.present _ hm'; rw [hnone] at this; cases this
  rcases env_insert_installs hi with hinst | ⟨hnsp, hinst⟩
  · refine ⟨d.name :: N, ⟨List.nodup_cons.mpr ⟨hnotin, T.nodup⟩, fun n hn => ?_, ?_,
      fun text h => (hng text).trans (T.names text h), fun t n ht hn hnN => ?_⟩⟩
    · rcases List.mem_cons.mp hn with rfl | hn
      · simp
      · rw [hupd n (fun h => hnotin (h ▸ hn))]; exact T.present n hn
    · rw [hinst, T.installs, List.length_cons]; omega
    · rw [hupd n (fun h => hnN (h ▸ List.mem_cons_self))]
      exact T.rows t n ht hn (fun h => hnN (List.mem_cons_of_mem _ h))
  · refine ⟨N, ⟨T.nodup, fun n hn => ?_, by rw [hinst]; exact T.installs,
      fun text h => (hng text).trans (T.names text h), fun t n ht hn hnN => ?_⟩⟩
    · rw [hupd n (fun h => hnotin (h ▸ hn))]; exact T.present n hn
    · have hne : n ≠ d.name := by
        rintro rfl
        exact hnsp t (hnt.2.2.2.2.2.1 t _ (by rw [T.names t ht]; exact hn)) ht
      rw [hupd n hne]
      exact T.rows t n ht hn hnN

/-- A step that writes no row and keeps the spelling texts' slots and the install counter keeps the track. -/
theorem SpellTrack.keep {e0 e e' : env.Environment} {rows0 rows : U32 → Option env.Decl} {N : List U32}
    (T : SpellTrack e0 e rows0 rows N) (hinst : e'.synthetic_installs = e.synthetic_installs)
    (hnames : ∀ text, SpellingText text → nameGet e' text = nameGet e text) :
    SpellTrack e0 e' rows0 rows N :=
  ⟨T.nodup, T.present, by rw [hinst]; exact T.installs, fun text h => (hnames text h).trans (T.names text h), T.rows⟩

/-- A step that keeps which rows are present keeps the track. -/
theorem SpellTrack.rowsPresent {e0 e : env.Environment} {rows0 rows rows' : U32 → Option env.Decl} {N : List U32}
    (T : SpellTrack e0 e rows0 rows N) (hp : ∀ n, (rows' n).isSome = (rows n).isSome) :
    SpellTrack e0 e rows0 rows' N :=
  ⟨T.nodup, fun n hn => (hp n).trans (T.present n hn), T.installs, T.names,
    fun t n ht hn hnN => (hp n).trans (T.rows t n ht hn hnN)⟩

/-- At an input whose context, views, source and generations are those of a fresh capture, a tracked
environment keeps the cache clean. -/
theorem SpellTrack.cached {cap inp : parse.Input} {rows0 rows : U32 → Option env.Decl} {N : List U32}
    (T : SpellTrack cap.env inp.env rows0 rows N) (hr0 : EnvRows cap.env rows0) (hr : EnvRows inp.env rows)
    (cache : CachedContextOK cap) (hreset : cap.context_reset = false)
    (hsrc : cap.context_source = (cap.env.synthetic_installs, cap.views.current, cap.views.generation))
    (idle : cap.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash cap.views.local = ok 0#usize)
    (unpacked : cap.env.name_map.flat = none)
    (hctx : inp.context = cap.context) (hv : inp.views = cap.views) (_hrs : inp.context_reset = cap.context_reset)
    (hso : inp.context_source = cap.context_source) (hgen : inp.generations = cap.generations) :
    CachedContextOK inp := by
  obtain ⟨hres, hlive, hle, hspell⟩ := cache
  refine ⟨fun i text o ht hk => ?_, by rw [hctx]; exact hlive, by rw [hctx, hgen]; exact hle,
    fun _ hs text hst o ho => ?_⟩
  · rw [hctx, resolve_nonlive_env hlive]
    exact hres i text o ht (by rw [← hctx]; exact hk)
  · have hinst : inp.env.synthetic_installs = cap.env.synthetic_installs := by
      have := hs.symm.trans (hso.trans hsrc)
      exact (Prod.mk.inj this).1
    have hN : N = [] := by
      have h1 := T.installs
      rw [hinst] at h1
      have h2 := nodup_u32_length T.nodup
      have h3 := cap.env.synthetic_installs.hBounds
      simp only [UScalarTy.numBits] at h3
      cases N with
      | nil => rfl
      | cons a N =>
        simp only [List.length_cons] at h1 h2
        omega
    subst hN
    have total : ∃ o', nameGet cap.env text = ok o' := by
      unfold nameGet storage.Map.get
      simp only [alloc.sync.Arc.deref]
      rw [hashmap_get _ _ _ (f := id) (fun _ => rfl) Str.Insts.CoreHashHash lawfulEq_str _ text, bind_ok]
      cases ((cap.env.name_map.local.contents.entries.find? (fun p => decide (id p.1 = text))).map Prod.snd) with
      | none => exact ⟨none, by simp [unpacked, core.option.Option.is_none]⟩
      | some v => exact ⟨some v, rfl⟩
    obtain ⟨o', hn0⟩ := total
    have hn : nameGet inp.env text = ok o' := (T.names text hst).trans hn0
    have hidle : inp.views.current = none := by rw [hv]; exact idle
    have hloc : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash inp.views.local = ok 0#usize := by rw [hv]; exact localLen
    have hsp : parse.views.Input.spelling inp text = parse.views.Input.spelling cap text := by
      rw [spelling_idle_rows hr hidle hloc hn, spelling_idle_rows hr0 idle localLen hn0]
      cases o' with
      | none => rfl
      | some n => simp only [Option.bind_some, T.rows text n hst hn0 List.not_mem_nil]
    rw [hctx, resolve_nonlive_env hlive]
    exact hspell hreset hsrc text hst o (by rw [← hsp]; exact ho)

/-- The cached context of `inp` is the one captured fresh at `cap`, and since then the environment only
wrote tracked rows. -/
structure CacheTrack (cap inp : parse.Input) : Prop where
  cache : CachedContextOK cap
  reset : cap.context_reset = false
  source : cap.context_source = (cap.env.synthetic_installs, cap.views.current, cap.views.generation)
  idle : cap.views.current = none
  localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash cap.views.local = ok 0#usize
  unpacked : cap.env.name_map.flat = none
  track : ∃ rows0 rows N, EnvRows cap.env rows0 ∧ EnvRows inp.env rows ∧ SpellTrack cap.env inp.env rows0 rows N
  tables : NameTablesOK inp.env
  flat : inp.env.name_map.flat = none
  context : inp.context = cap.context
  views : inp.views = cap.views
  resetEq : inp.context_reset = cap.context_reset
  sourceEq : inp.context_source = cap.context_source
  generations : inp.generations = cap.generations

theorem CacheTrack.cached {cap inp : parse.Input} (T : CacheTrack cap inp) : CachedContextOK inp := by
  obtain ⟨rows0, rows, N, hr0, hr, S⟩ := T.track
  exact S.cached hr0 hr T.cache T.reset T.source T.idle T.localLen T.unpacked T.context T.views T.resetEq
    T.sourceEq T.generations

/-- A fresh capture starts a track at itself. -/
theorem CacheTrack.start {inp : parse.Input} {rows : U32 → Option env.Decl} (cache : CachedContextOK inp)
    (hreset : inp.context_reset = false)
    (hsrc : inp.context_source = (inp.env.synthetic_installs, inp.views.current, inp.views.generation))
    (idle : inp.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.local = ok 0#usize)
    (unpacked : inp.env.name_map.flat = none) (hr : EnvRows inp.env rows) (hnt : NameTablesOK inp.env) :
    CacheTrack inp inp :=
  ⟨cache, hreset, hsrc, idle, localLen, unpacked, ⟨rows, rows, [], hr, hr, SpellTrack.refl _ _⟩, hnt, unpacked,
    rfl, rfl, rfl, rfl, rfl⟩

/-- A capture from a tracked input starts a track at its output. -/
theorem CacheTrack.capture {cap inp out : parse.Input} {ctx : synthetic.Context} (T : CacheTrack cap inp)
    (h : parse.views.Input.context inp = ok (ctx, out)) :
    CacheTrack out out := by
  obtain ⟨hreset, hsrc, cache⟩ := input_context_cached T.cached h
  obtain ⟨shape, -⟩ := input_context_progress h
  have he : out.env = inp.env := by rw [shape]
  have hv : out.views = inp.views := by rw [shape]
  obtain ⟨-, rows, -, -, hr, -⟩ := T.track
  exact CacheTrack.start cache hreset hsrc (by rw [hv, T.views]; exact T.idle) (by rw [hv, T.views]; exact T.localLen)
    (by rw [he]; exact T.flat) (by rw [he]; exact hr) (by rw [he]; exact T.tables)

/-- A step that keeps the environment and the context fields keeps the track. -/
theorem CacheTrack.congr {cap inp inp' : parse.Input} (T : CacheTrack cap inp) (he : inp'.env = inp.env)
    (hc : inp'.context = inp.context) (hv : inp'.views = inp.views) (hr : inp'.context_reset = inp.context_reset)
    (hs : inp'.context_source = inp.context_source) (hg : inp'.generations = inp.generations) :
    CacheTrack cap inp' := by
  obtain ⟨rows0, rows, N, hr0, hrw, S⟩ := T.track
  exact ⟨T.cache, T.reset, T.source, T.idle, T.localLen, T.unpacked,
    ⟨rows0, rows, N, hr0, by rw [he]; exact hrw, by rw [he]; exact S⟩, by rw [he]; exact T.tables,
    by rw [he]; exact T.flat, hc.trans T.context, hv.trans T.views, hr.trans T.resetEq, hs.trans T.sourceEq, hg.trans T.generations⟩

/-- Writing a row keeps the track. -/
theorem CacheTrack.insert {cap inp : parse.Input} {d : env.Decl} {e : env.Environment} (T : CacheTrack cap inp)
    (hi : env.Environment.insert inp.env d = ok (.Ok (), e)) : CacheTrack cap { inp with env := e } := by
  obtain ⟨rows0, rows, N, hr0, hrw, S⟩ := T.track
  obtain ⟨-, hrw', hn, hm, hk, hint⟩ := env_insert_rows hrw hi
  obtain ⟨N', S'⟩ := S.insert hrw T.tables hi
  exact ⟨T.cache, T.reset, T.source, T.idle, T.localLen, T.unpacked, ⟨rows0, _, N', hr0, hrw', S'⟩,
    T.tables.congr hn hm hk hint, by change e.name_map.flat = none; rw [hm]; exact T.flat, T.context, T.views,
    T.resetEq, T.sourceEq, T.generations⟩

/-- A row write, refused or not, keeps the track. -/
theorem CacheTrack.insertAny {cap inp : parse.Input} {d : env.Decl} {e : env.Environment}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} (T : CacheTrack cap inp)
    (hi : env.Environment.insert inp.env d = ok (r, e)) : CacheTrack cap { inp with env := e } := by
  cases r with
  | Ok u => cases u; exact T.insert hi
  | Err x => rw [env_insert_err hi]; exact T

end Layered.Check
