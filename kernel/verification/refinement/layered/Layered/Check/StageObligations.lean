import Layered.Check.StageTrack
import Layered.Check.HolderTransport

/-!
# Stage obligations at a captured context

A stage of an inductive block captures the context, selects its store and starts a checker there. At a capture from an input whose cache is clean, the captured context is not live, so its known constants are the ones it recorded, which resolve as the context does; a spelling it resolves names a present row, so the reserved `Nat` constructors are safe rows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem known_new_nonlive {ev : env.Environment} {ctx : synthetic.Context} (hl : ctx.live = false) :
    nbe.Known.new ev ctx = ok ctx.known := by
  simp [nbe.Known.new, synthetic.known, hl]

theorem KnownResolutions.knownOK {ev : env.Environment} {ctx : synthetic.Context} {k : nbe.Known}
    (h : KnownResolutions ev ctx k) : KnownOK ev ctx k := by
  intro slot text hm
  simp only [knownSlots, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h 0 _ _ (by simp [knownTexts]) (by simp [knownOptions])
  · exact h 1 _ _ (by simp [knownTexts]) (by simp [knownOptions])
  · exact h 2 _ _ (by simp [knownTexts]) (by simp [knownOptions])
  · exact h 3 _ _ (by simp [knownTexts]) (by simp [knownOptions])
  · exact h 4 _ _ (by simp [knownTexts]) (by simp [knownOptions])
  · exact h 5 _ _ (by simp [knownTexts]) (by simp [knownOptions])
  · exact h 6 _ _ (by simp [knownTexts]) (by simp [knownOptions])
  · exact h 7 _ _ (by simp [knownTexts]) (by simp [knownOptions])
  · exact h 8 _ _ (by simp [knownTexts]) (by simp [knownOptions])
  · exact h 9 _ _ (by simp [knownTexts]) (by simp [knownOptions])
  · exact h 10 _ _ (by simp [knownTexts]) (by simp [knownOptions])
  · exact h 11 _ _ (by simp [knownTexts]) (by simp [knownOptions])

/-- Fixed spelling resolutions of a checker agree with the view it captured. -/
def SpellingAgrees (inp : parse.Input) (ctx : synthetic.Context) : Prop :=
  ∀ text, SpellingText text → synthetic.resolve inp.env ctx text = parse.views.Input.spelling inp text

theorem PackageCapture.spelling_agrees {entry : parse.Input} (p : PackageCapture entry)
    (cache : CachedContextOK entry) (unpacked : entry.env.name_map.flat = none) (route : SpellingRouteTotal entry)
    {rows : U32 → Option env.Decl} (table : EnvRows entry.env rows) : SpellingAgrees p.taken p.ctx := by
  intro text fixed
  obtain ⟨reset, source, cached⟩ := input_context_cached cache p.capture
  obtain ⟨shape, context, _⟩ := input_context_progress p.capture
  obtain ⟨result, spelling⟩ := spelling_returns table unpacked route fixed
  have reached : parse.views.Input.spelling p.captured text = ok result := by rw [shape]; exact spelling
  have read := cached.2.2.2 reset source text fixed result reached
  obtain ⟨_, _, _, taken, _⟩ := package_store_fields p.selectStore
  rw [taken, context]
  change synthetic.resolve p.captured.env p.captured.context text = parse.views.Input.spelling p.captured text
  exact read.trans reached.symm

/-- A captured spelling can drop a raw LIVE slot. A positive result
still names the same raw key. -/
theorem SpellingAgrees.resolve_live {inp : parse.Input} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (agreement : SpellingAgrees inp ctx) (table : EnvRows inp.env rows)
    {text : Str} (fixed : SpellingText text) {result : Option U32}
    (captured : synthetic.resolve inp.env ctx text = ok result) :
    result = none ∨ synthetic.resolve inp.env synthetic.Context.LIVE text = ok result := by
  cases result with
  | none => exact .inl rfl
  | some key =>
    have read := (agreement text fixed).symm.trans captured
    have lookup := (spelling_positive table read).1
    exact .inr (by rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE]), lookup, bind_ok])

/-- A positive spelling in the captured context names a present row in
the actual view. -/
theorem PackageCapture.resolve_present {entry : parse.Input} (p : PackageCapture entry)
    (cache : CachedContextOK entry) (unpacked : entry.env.name_map.flat = none) (route : SpellingRouteTotal entry)
    {rows : U32 → Option env.Decl} (table : EnvRows entry.env rows) :
    ∀ text, SpellingText text → ∀ n, synthetic.resolve entry.env p.ctx text = ok (some n) → (rows n).isSome := by
  intro text fixed n resolves
  have read := p.spelling_agrees cache unpacked route table text fixed
  rw [p.fields.2.1, resolves] at read
  exact (spelling_positive (p.fields.2.1.symm ▸ table) read.symm).2.1

theorem spellings_val : synthetic.SPELLINGS.val = spellingStrings.map toStr := by
  unfold synthetic.SPELLINGS spellingStrings
  simp [Aeneas.Std.Array.make]

theorem spellingText_natZero : SpellingText (toStr "Nat.zero") :=
  ⟨13, by rw [spellings_val]; simp [spellingStrings]⟩

theorem spellingText_natSucc : SpellingText (toStr "Nat.succ") :=
  ⟨12, by rw [spellings_val]; simp [spellingStrings]⟩

/-- When the engine's context resolves the `Nat` constructors' spellings to present rows, they are safe
rows of the engine's world. -/
theorem natReservedOK_engine {en : nbe.Engine} {rows : U32 → Option env.Decl}
    (hE : EnvOK en.t en.env en.context rows) (hK : KnownOK en.env en.context en.known)
    (hpres : ∀ text, SpellingText text → ∀ n, synthetic.resolve en.env en.context text = ok (some n) →
      (rows n).isSome) : NatReservedOK (engineWorld en) := by
  have reserved : ∀ (k : Option U32) (text : Str) (z : U32), (k, text) ∈ knownSlots en.known →
      SpellingText text → text ∈ reservedTexts → k = some z → (engineWorld en).ReservedSafe k z := by
    intro k text z hm hst htx hk
    have hres : synthetic.resolve en.env en.context text = ok (some z) := by rw [← hk]; exact hK k text hm
    have hp := hpres text hst z hres
    cases hrz : rows z with
    | none => rw [hrz] at hp; cases hp
    | some d =>
      have hname := hE.reservedNamed text z htx hres
      obtain ⟨hu, hpa⟩ := hE.reservedSafe z d text hrz hname htx
      exact ⟨hk, declInfo d, by rw [engineWorld_decl_rows hE.table, hrz]; rfl, hu, hpa⟩
  exact ⟨fun z hz => reserved en.known.nat_zero (toStr "Nat.zero") z (by simp [knownSlots]) spellingText_natZero
      (by simp [reservedTexts]) hz,
    fun s hs => reserved en.known.nat_succ (toStr "Nat.succ") s (by simp [knownSlots]) spellingText_natSucc
      (by simp [reservedTexts]) hs⟩

theorem source_ne_self (a : U64 × Option U32 × U64) :
    TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne core.cmp.PartialEqU64
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU32) core.cmp.PartialEqU64 a a =
      ok false := by
  obtain ⟨i, o, j⟩ := a
  cases o <;> simp [TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne, core.cmp.impls.PartialEqU64.ne,
    core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq, liftFun2,
    core.cmp.impls.PartialEqU32.eq, bind_ok]

/-- A capture whose source is current and which is not reset returns the cached context and leaves the
input as it is (`parse/views.rs:805-820`). -/
theorem input_context_reuse {inp out : parse.Input} {ctx : synthetic.Context} (hr : inp.context_reset = false)
    (hs : inp.context_source = (inp.env.synthetic_installs, inp.views.current, inp.views.generation))
    (h : parse.views.Input.context inp = ok (ctx, out)) : ctx = inp.context ∧ out = inp := by
  unfold parse.views.Input.context at h
  rw [hs, source_ne_self, bind_ok] at h
  simp only [Bool.false_eq_true, ↓reduceIte, hr, lift, alloc.sync.Arc.clone, bind_ok] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl⟩

theorem rowsKept_refl (ev : env.Environment) : RowsKept ev ev := fun _ d h => ⟨d, h, RowKept.refl d⟩

theorem PackageCapture.takenFields {entry : parse.Input} (p : PackageCapture entry) :
    p.taken.context = p.ctx ∧ p.taken.views = entry.views ∧ p.taken.base_verdicts = entry.base_verdicts := by
  obtain ⟨shape, hctx, -⟩ := input_context_progress p.capture
  obtain ⟨_, _, _, htk, _⟩ := package_store_fields p.selectStore
  refine ⟨by rw [htk]; exact hctx.symm, by rw [htk, shape], by rw [htk, shape]⟩

theorem PackageCapture.live {entry : parse.Input} (p : PackageCapture entry) (cache : CachedContextOK entry) :
    p.ctx.live = false := by
  obtain ⟨-, -, c'⟩ := input_context_cached cache p.capture
  obtain ⟨-, hctx, -⟩ := input_context_progress p.capture
  rw [hctx]; exact c'.2.1

theorem PackageCapture.knownNew {entry : parse.Input} (p : PackageCapture entry) (cache : CachedContextOK entry) :
    nbe.Known.new p.taken.env p.ctx = ok p.ctx.known :=
  known_new_nonlive (p.live cache)

theorem PackageCapture.resolutions {entry : parse.Input} (p : PackageCapture entry)
    (cache : KnownResolutions entry.env entry.context entry.context.known) :
    KnownResolutions p.taken.env p.ctx p.ctx.known := by
  obtain ⟨shape, -, res, -⟩ := input_context_fields cache p.capture
  obtain ⟨-, he, -⟩ := p.fields
  have hce : p.captured.env = entry.env := by rw [shape]
  rw [he, ← hce]; exact res

theorem PackageCapture.knownOK {entry : parse.Input} (p : PackageCapture entry)
    (cache : KnownResolutions entry.env entry.context entry.context.known) :
    KnownOK p.taken.env p.ctx p.ctx.known :=
  (p.resolutions cache).knownOK

/-- A capture whose context shares the generation of the entry's cached context returns that context. -/
theorem PackageCapture.same_of_generation {entry : parse.Input} (p : PackageCapture entry)
    (cache : CachedContextOK entry) (hg : entry.context.generation = p.ctx.generation) : p.ctx = entry.context := by
  obtain ⟨-, -, -, -, prog⟩ := input_context_fields cache.1 p.capture
  rcases prog with h | h
  · exact h
  · exfalso
    have h1 := cache.2.2.1
    rw [hg] at h1
    omega

/-- The verdict map of the previous checker is justified at a stage checker when the stage context's
known constants are its key. -/
theorem PackageCapture.nativeOld {entry : parse.Input} (p : PackageCapture entry) {ck : check.Checker}
    {s : nbe.Store} (cache : KnownResolutions entry.env entry.context entry.context.known)
    (holder : HolderOK entry.t entry.env s.verdict_known s.native)
    (ht : ck.en.t = p.taken.t) (he : ck.en.env = p.taken.env) (hc : ck.en.context = p.ctx) :
    synthetic.Context.impl.known p.ctx = ok s.verdict_known → NativeOK (engineWorld ck.en) ⟨s, p.taken.env⟩ := by
  intro hk
  unfold synthetic.Context.impl.known at hk
  obtain ⟨_, _, hk⟩ := bind_eq_ok hk
  have hvk := Result.ok_injective hk
  obtain ⟨htt, hee, -⟩ := p.fields
  have res := p.resolutions cache
  rw [hee] at res
  have hv : VerdictsOK entry.t entry.env p.ctx s.native := holder p.ctx (by rw [← hvk]; exact res.headsAt)
  have hv' : VerdictsOK ck.en.t ck.en.env ck.en.context s.native := by rw [ht, he, hc, htt, hee]; exact hv
  exact hv'.nativeOK_for

/-- A fresh checker over a store whose key is the context's known constants keeps its verdict map. -/
theorem checker_with_safety_store {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    (h : check.Checker.with_safety t ev ctx s params unsafe_ = ok ck) (hk : nbe.Known.new ev ctx = ok s.verdict_known) :
    ck.en.s.native = s.native ∧ ck.en.s.verdict_known = s.verdict_known := by
  unfold check.Checker.with_safety at h
  obtain ⟨store1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨en, hnew, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨-, -, -, hkn, -, -, -, -, hvk, hkeep, -⟩ := engine_new_fields hnew
  have hkk : en.known = s.verdict_known := Result.ok_injective (hkn.symm.trans hk)
  have h1 : store1.verdict_known = s.verdict_known ∧ store1.native = s.native := by
    unfold nbe.Store.new_local_context at hs1
    simp only [lift, bind_ok] at hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    cases Result.ok_injective hs1
    exact ⟨rfl, rfl⟩
  exact ⟨(hkeep (h1.1.trans hkk.symm)).trans h1.2, hvk.trans hkk⟩

/-- A continuing checker over a store whose key is the context's known constants keeps its verdict map. -/
theorem checker_continuing_store {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    {locals : alloc.vec.Vec (U32 × Option U32)} {lbs : alloc.vec.Vec (U32 × U32)}
    (h : check.Checker.continuing t ev ctx s params unsafe_ locals lbs = ok ck)
    (hk : nbe.Known.new ev ctx = ok s.verdict_known) :
    ck.en.s.native = s.native ∧ ck.en.s.verdict_known = s.verdict_known := by
  unfold check.Checker.continuing at h
  obtain ⟨e, hnew, h⟩ := bind_eq_ok h
  obtain ⟨e1, hil, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold nbe.Engine.initialize_locals at hil
  obtain ⟨b, -, hil⟩ := bind_eq_ok hil
  obtain ⟨_, -, hil⟩ := bind_eq_ok hil
  cases Result.ok_injective hil
  obtain ⟨-, -, -, hkn, -, -, -, -, hvk, hkeep, -⟩ := engine_new_fields hnew
  have hkk : e.known = s.verdict_known := Result.ok_injective (hkn.symm.trans hk)
  exact ⟨hkeep hkk.symm, hvk.trans hkk⟩

theorem declsKept_of_rows {ev ev' : env.Environment} {rows rows' : U32 → Option env.Decl} (h : EnvRows ev rows)
    (h' : EnvRows ev' rows') (hsub : ∀ m d, rows m = some d → rows' m = some d) :
    ∀ m d, lookupDeclInMap ev.decls m = ok (some d) → lookupDeclInMap ev'.decls m = ok (some d) := fun m d hd => by
  rw [h'.map, hsub m d (Result.ok_injective ((h.map m).symm.trans hd))]

theorem rowsKept_of_rows {ev ev' : env.Environment} {rows rows' : U32 → Option env.Decl} (h : EnvRows ev rows)
    (h' : EnvRows ev' rows') (hsub : ∀ m d, rows m = some d → rows' m = some d) : RowsKept ev ev' :=
  fun m d hd => ⟨d, declsKept_of_rows h h' hsub m d hd, RowKept.refl d⟩

end Layered.Check
