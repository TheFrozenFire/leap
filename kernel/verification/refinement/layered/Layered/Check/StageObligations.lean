import Layered.Check.GenerateInnerOk
import Layered.Check.StageTrack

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

theorem nameGet_total {ev : env.Environment} (unpacked : ev.name_map.flat = none) (text : Str) :
    ∃ o, nameGet ev text = ok o := by
  unfold nameGet storage.Map.get
  simp only [alloc.sync.Arc.deref]
  rw [hashmap_get _ _ _ (f := id) (fun _ => rfl) Str.Insts.CoreHashHash lawfulEq_str _ text, bind_ok]
  cases ((ev.name_map.local.contents.entries.find? (fun p => decide (id p.1 = text))).map Prod.snd) with
  | none => exact ⟨none, by simp [unpacked, core.option.Option.is_none]⟩
  | some v => exact ⟨some v, rfl⟩

/-- At a capture from an input with a clean cache, idle views and unpacked name map, a spelling the
captured context resolves to a slot names a present row. -/
theorem PackageCapture.resolve_present {entry : parse.Input} (p : PackageCapture entry)
    (cache : CachedContextOK entry) (unpacked : entry.env.name_map.flat = none)
    (idle : entry.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash entry.views.local = ok 0#usize)
    {rows : U32 → Option env.Decl} (hr : EnvRows entry.env rows) :
    ∀ text, SpellingText text → ∀ n, synthetic.resolve entry.env p.ctx text = ok (some n) → (rows n).isSome := by
  intro text hst n hn
  obtain ⟨hreset, hsrc, cache'⟩ := input_context_cached cache p.capture
  obtain ⟨shape, hctx, -⟩ := input_context_progress p.capture
  have he : p.captured.env = entry.env := by rw [shape]
  have hv : p.captured.views = entry.views := by rw [shape]
  obtain ⟨o, ho⟩ := nameGet_total unpacked text
  have hsp := spelling_idle_rows (inp := p.captured) (by rw [he]; exact hr) (by rw [hv]; exact idle)
    (by rw [hv]; exact localLen) (by rw [he]; exact ho)
  have hres := cache'.2.2.2 hreset hsrc text hst _ hsp
  rw [he, ← hctx, hn] at hres
  cases o with
  | none => cases Result.ok_injective hres
  | some m =>
    simp only [Option.bind_some] at hres
    split at hres
    · rename_i hm
      cases Option.some.inj (Result.ok_injective hres)
      exact hm
    · cases Result.ok_injective hres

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

end Layered.Check
