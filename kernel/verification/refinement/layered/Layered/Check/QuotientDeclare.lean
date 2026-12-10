import Layered.Check.SpellingSearch
import Layered.Check.WorldMatches
import Layered.Check.CheckEq
import Layered.Check.EnvNames

/-!
# Declaring a Quotient Primitive

The steps of `quotient::declare` (`quotient.rs:16-96`) around the two signature checks: the
closedness check of the declared type and `builtins::validate` on a quotient name.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `Input::check_closed` (`parse.rs`): an accepted root is a closed term of the store. -/
theorem check_closed_ok {inp : parse.Input} {n root : U32}
    (hok : StoreOK inp.t.u.levels inp.t.scope)
    (h : parse.Input.check_closed inp n root = Result.ok (.Ok ())) : TermClosed inp.t root := by
  unfold parse.Input.check_closed at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hs' : s = inp.t.scope := by
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
    exact (Result.ok_injective hs).symm
  subst hs'
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | false =>
    unfold scope_backend.Storage.has_free_at at hb
    simp only [lift, bind_ok] at hb
    obtain ⟨p, hp, hf⟩ := bind_eq_ok hb
    have hc : arenaCell inp.t.scope.packed root.val = some p := by
      have := arenaCell_of_index (α := scope_backend.PackedNode) hp
      rwa [cast_usize_val] at this
    obtain ⟨raw, hraw⟩ := hok.terms.decodes root (hok.terms.store.packed.some_lt hc)
    have hm := hok.terms.cells root p raw hc hraw
    unfold scope_backend.PackedNode.has_free at hf
    simp only [lift, bind_ok] at hf
    have hz : inlineFree p = 0#u8 := by simpa [inlineFree] using Result.ok_injective hf
    have hlt : inlineFree p < scope_backend.FREE_SAT := by rw [hz, free_sat_val]; decide
    have hfb := hm.freeInline hlt
    rw [hz] at hfb
    exact ⟨raw, hraw, by simpa using hfb.symm⟩
  | true =>
    simp only [↓reduceIte] at h
    iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

/-- The quotient names have no reserved shape. -/
theorem reserved_shape_quot {x : Str}
    (hx : x = toStr "Quot" ∨ x = toStr "Quot.mk" ∨ x = toStr "Quot.lift" ∨ x = toStr "Quot.ind") :
    builtins.reserved_shape x = Result.ok none := by
  unfold builtins.reserved_shape
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok]
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp (disch := (rw [U32.max_eq]; decide)) [toStr_eq_iff]

/-! ### Engines a checker starts -/

/-- Engine construction reads its packed and extra overlays from the frozen store it is given and its
declaration metadata from the environment's checking cache, and keeps native entries exactly on a
matching verdict key. -/
theorem engine_new_overlay_fields {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {frozen : Option term.Frozen} {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool}
    {en : nbe.Engine}
    (h : nbe.Engine.new t frozen ev ctx s params unsafe_ partial_ = Result.ok en) :
    en.t = t ∧ en.env = ev ∧ en.context = ctx ∧ nbe.Known.new ev ctx = Result.ok en.known ∧
      en.packed.val = frozen.elim ([] : List _) (fun f => (alloc.sync.Arc.deref f.packed).values.val) ∧
      en.extra.val = frozen.elim ([] : List _) (fun f => (alloc.sync.Arc.deref f.extra).values.val) ∧
      en.locals.val = [] ∧ en.d = 0#u32 ∧
      en.s.verdict_known = en.known ∧
      (s.verdict_known = en.known → en.s.native = s.native) ∧
      (s.verdict_known ≠ en.known → en.s.native.contents.entries = []) ∧
      en.decl_meta.val = ((ev.checking_cache.bind fun c => (alloc.sync.Arc.deref c).decl_meta).elim ([] : List _)
        fun v => v.val) := by
  unfold nbe.Engine.new at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨⟨frozen1, env2, context1, s2, scope1⟩, hfr, hk⟩ := bind_eq_ok h
  have hfs : frozen1 = frozen ∧ env2 = ev ∧ context1 = ctx ∧ s2.verdict_known = s.verdict_known ∧
      s2.native = s.native := by
    cases s1 with
    | inl _ =>
      iterate 8 obtain ⟨_, _, hfr⟩ := bind_eq_ok hfr
      cases Result.ok_injective hfr
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | inr t1 =>
      cases Result.ok_injective hfr
      split at hs1
      · obtain ⟨s2', hs2', hs1⟩ := bind_eq_ok hs1
        cases s2' with
        | inl _ => cases Result.ok_injective hs1
        | inr y =>
          cases Result.ok_injective hs1
          split at hs2'
          · obtain ⟨s3', hs3', hs2'⟩ := bind_eq_ok hs2'
            cases s3' with
            | inl _ => cases Result.ok_injective hs2'
            | inr z =>
              cases Result.ok_injective hs2'
              split at hs3'
              · obtain ⟨b2, _, hs3'⟩ := bind_eq_ok hs3'
                split at hs3'
                · cases Result.ok_injective hs3'
                  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
                · cases Result.ok_injective hs3'
              · cases Result.ok_injective hs3'
          · cases Result.ok_injective hs2'
      · cases Result.ok_injective hs1
  obtain ⟨hf1, he2, hc2, hvk, hnat⟩ := hfs
  obtain ⟨known, hknown, hk⟩ := bind_eq_ok hk
  obtain ⟨s3, hs3, hk⟩ := bind_eq_ok hk
  obtain ⟨s4, hs4, hk⟩ := bind_eq_ok hk
  obtain ⟨s5, hs5, hk⟩ := bind_eq_ok hk
  obtain ⟨s6, hs6, hk⟩ := bind_eq_ok hk
  obtain ⟨s7, hs7, hk⟩ := bind_eq_ok hk
  obtain ⟨o, ho, hk⟩ := bind_eq_ok hk
  obtain ⟨o1, ho1, hk⟩ := bind_eq_ok hk
  obtain ⟨s8, hs8, hk⟩ := bind_eq_ok hk
  obtain ⟨s9, hs9, hk⟩ := bind_eq_ok hk
  iterate 4 obtain ⟨_, _, hk⟩ := bind_eq_ok hk
  cases Result.ok_injective hk
  subst hf1 he2 hc2
  simp only [lift] at hs4 hs6 hs8 hs9
  cases Result.ok_injective hs4
  cases Result.ok_injective hs6
  cases Result.ok_injective hs8
  cases Result.ok_injective hs9
  have hverd : s3.verdict_known = known ∧ (s.verdict_known = known → s3.native = s.native) ∧
      (s.verdict_known ≠ known → s3.native.contents.entries = []) := by
    rw [keep_verdicts_for_spec] at hs3
    split at hs3
    · rename_i heq
      cases Result.ok_injective hs3
      exact ⟨heq, fun _ => hnat, fun hne => absurd (hvk.symm.trans heq) hne⟩
    · rename_i hne
      obtain ⟨vs, hvs, hs3⟩ := bind_eq_ok hs3
      cases Result.ok_injective hs3
      refine ⟨rfl, fun heq => absurd (hvk.trans heq) hne, fun _ => ?_⟩
      simp only [std.collections.hash.map.HashMap.clear] at hvs
      cases Result.ok_injective hvs
      rfl
  refine ⟨rfl, rfl, rfl, hknown, ?_, ?_, rfl, rfl, hverd.1, hverd.2.1, hverd.2.2, ?_⟩
  · cases frozen1 with
    | none =>
      simp only [core.option.Option.map_or] at hs5
      cases Result.ok_injective hs5
      rfl
    | some fz =>
      simp only [core.option.Option.map_or,
        nbe.Engine.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared1FrozenShared2SlicePackedNode.call_once,
        term.Frozen.impl.packed, storage.Base.contiguous, bind_ok] at hs5
      cases Result.ok_injective hs5
      first | rfl | simp [alloc.vec.Vec.deref]
  · cases frozen1 with
    | none =>
      simp only [core.option.Option.map_or] at hs7
      cases Result.ok_injective hs7
      rfl
    | some fz =>
      simp only [core.option.Option.map_or,
        nbe.Engine.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1FrozenShared2SliceArrayU322.call_once,
        term.Frozen.impl.extra, storage.Base.contiguous, bind_ok] at hs7
      cases Result.ok_injective hs7
      first | rfl | simp [alloc.vec.Vec.deref]
  · unfold env.Environment.impl.checking_cache at ho
    cases hcc : env2.checking_cache with
    | none =>
      simp only [hcc, core.option.Option.as_deref] at ho
      cases Result.ok_injective ho
      simp only [core.option.Option.and_then] at ho1
      cases Result.ok_injective ho1
      rfl
    | some c =>
      simp only [hcc, core.option.Option.as_deref, bind_ok] at ho
      cases Result.ok_injective ho
      simp only [core.option.Option.and_then,
        nbe.Engine.new.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared1CheckingCacheOptionShared2SliceDeclMeta.call_once,
        core.option.Option.as_deref, alloc.sync.Arc.deref, bind_ok] at ho1
      cases hdm : c.decl_meta with
      | none =>
        simp only [hdm] at ho1
        cases Result.ok_injective ho1
        simp [hdm, alloc.sync.Arc.deref, core.option.Option.unwrap_or]
        rfl
      | some v =>
        simp only [hdm] at ho1
        cases Result.ok_injective ho1
        simp [hdm, alloc.sync.Arc.deref, core.option.Option.unwrap_or, alloc.vec.Vec.deref]

/-- `Engine::new` (`nbe.rs`) without a frozen store keeps the term store, environment and context it is
given, starts with empty overlays and no locals, and reads its known constants from the environment. -/
theorem engine_new_fields {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool} {en : nbe.Engine}
    (h : nbe.Engine.new t none ev ctx s params unsafe_ partial_ = Result.ok en) :
    en.t = t ∧ en.env = ev ∧ en.context = ctx ∧ nbe.Known.new ev ctx = Result.ok en.known ∧
      en.packed.val = [] ∧ en.extra.val = [] ∧ en.locals.val = [] ∧ en.d = 0#u32 ∧
      en.s.verdict_known = en.known ∧
      (s.verdict_known = en.known → en.s.native = s.native) ∧
      (s.verdict_known ≠ en.known → en.s.native.contents.entries = []) ∧
      en.decl_meta.val = ((ev.checking_cache.bind fun c => (alloc.sync.Arc.deref c).decl_meta).elim ([] : List _)
        fun v => v.val) := engine_new_overlay_fields h

/-- `synthetic::position` (`synthetic.rs`) always answers. -/
theorem position_ok (text : Str) : ∃ r, synthetic.position text = Result.ok r := by
  obtain ⟨o, ho, _⟩ := synthetic_position_total_framing text
  exact ⟨o, ho⟩

/-- A live context's known constants are what their names resolve to. -/
private theorem resolve_live (ev : env.Environment) (text : Str) :
    synthetic.resolve ev synthetic.Context.LIVE text =
      synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev text := by
  obtain ⟨r, hr⟩ := position_ok text
  unfold synthetic.resolve
  rw [hr, bind_ok]
  simp only [synthetic.Context.LIVE, ↓reduceIte]
  rfl

theorem knownOK_live {ev : env.Environment} {known : nbe.Known}
    (h : nbe.Known.new ev synthetic.Context.LIVE = Result.ok known) : KnownOK ev synthetic.Context.LIVE known := by
  unfold nbe.Known.new synthetic.known at h
  simp only [synthetic.Context.LIVE, ↓reduceIte] at h
  unfold nbe.Known.resolved at h
  obtain ⟨o0, h0, h⟩ := bind_eq_ok h
  obtain ⟨o1, h1, h⟩ := bind_eq_ok h
  obtain ⟨o2, h2, h⟩ := bind_eq_ok h
  obtain ⟨o3, h3, h⟩ := bind_eq_ok h
  obtain ⟨o4, h4, h⟩ := bind_eq_ok h
  obtain ⟨o5, h5, h⟩ := bind_eq_ok h
  obtain ⟨o6, h6, h⟩ := bind_eq_ok h
  obtain ⟨o7, h7, h⟩ := bind_eq_ok h
  obtain ⟨o8, h8, h⟩ := bind_eq_ok h
  obtain ⟨o9, h9, h⟩ := bind_eq_ok h
  obtain ⟨o10, h10, h⟩ := bind_eq_ok h
  obtain ⟨o11, h11, h⟩ := bind_eq_ok h
  obtain ⟨o12, _, h⟩ := bind_eq_ok h
  obtain ⟨o13, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  intro slot text hmem
  simp only [knownSlots, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rw [resolve_live] <;> assumption

end Layered.Check
