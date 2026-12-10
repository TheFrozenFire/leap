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
  sorry

/-- The quotient names have no reserved shape. -/
theorem reserved_shape_quot {x : Str}
    (hx : x = toStr "Quot" ∨ x = toStr "Quot.mk" ∨ x = toStr "Quot.lift" ∨ x = toStr "Quot.ind") :
    builtins.reserved_shape x = Result.ok none := by
  unfold builtins.reserved_shape
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok]
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp (disch := (rw [U32.max_eq]; decide)) [toStr_eq_iff]

/-- `builtins::validate` (`builtins.rs:68-77`) accepts a quotient declaration with a quotient name
only when it is safe, and leaves the terms unchanged. -/
theorem validate_quotient_safe {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {d : env.Decl} {nm : alloc.sync.Arc Str} {k : String}
    (hname : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record ev.names
      (UScalar.cast .Usize d.name) = Result.ok nm)
    (hq : builtins.quotient_name nm = Result.ok true) (hs : builtins.reserved_shape nm = Result.ok none)
    (hk : d.kind = .Quot k)
    (h : builtins.validate t ev ctx d = Result.ok (.Ok (), t')) :
    d.unsafe_ = false ∧ d.«partial» = false ∧ t' = t := by
  sorry

/-- An occupied cell of an in-memory arena is what indexing it returns. -/
theorem arena_index_of_cell {α : Type} [Leap.EndStatement.ArenaRecord α] {a : verified_arena.Arena α} {i : Usize} {x : α}
    (hw : ArenaWF a) (h : arenaCell a i.val = some x) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record a i = Result.ok x := by
  sorry

private theorem cell_of_world {W : World} {nodes : Nat → Option expr_ast.Node}
    (hW : ∀ (e : U32) n, nodes e.val = some n → W.node e = some n) {e : U32} {raw : RawTerm}
    {x : expr_ast.Node} (hr : RawTermDenotes nodes e raw) (hc : W.node e = some x) :
    nodes e.val = some x := by
  have : ∃ n, nodes e.val = some n := by cases hr <;> exact ⟨_, by assumption⟩
  obtain ⟨n, hn⟩ := this
  rw [hW e n hn] at hc
  cases hc
  exact hn

/-- A world agreeing with a node table on its occupied cells sees a free variable in a term only
where the term's raw reading has one. -/
theorem hasFree_raw_of_agree {W : World} {nodes : Nat → Option expr_ast.Node}
    (hW : ∀ (e : U32) n, nodes e.val = some n → W.node e = some n) :
    ∀ {e : U32}, HasFree W e → ∀ {raw : RawTerm}, RawTermDenotes nodes e raw → 0 < raw.freeBound := by
  intro e h
  induction h with
  | free hc =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    have := raw_inv hc hr; simp only [RawOfNode] at this; subst this
    simp [RawTerm.freeBound]
  | appL hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rf, ra, rfl, hf, _⟩ := raw_inv hc hr
    have := ih hf; simp only [RawTerm.freeBound]; omega
  | appR hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rf, ra, rfl, _, ha⟩ := raw_inv hc hr
    have := ih ha; simp only [RawTerm.freeBound]; omega
  | lamD hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rt, rb, rfl, ht, _⟩ := raw_inv hc hr
    have := ih ht; simp only [RawTerm.freeBound]; omega
  | lamB hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rt, rb, rfl, _, hb⟩ := raw_inv hc hr
    have := ih hb; simp only [RawTerm.freeBound]; omega
  | piD hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rt, rb, rfl, ht, _⟩ := raw_inv hc hr
    have := ih ht; simp only [RawTerm.freeBound]; omega
  | piB hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rt, rb, rfl, _, hb⟩ := raw_inv hc hr
    have := ih hb; simp only [RawTerm.freeBound]; omega
  | letT hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rt, rv, rb, rfl, ht, _, _⟩ := raw_inv hc hr
    have := ih ht; simp only [RawTerm.freeBound]; omega
  | letV hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rt, rv, rb, rfl, _, hv, _⟩ := raw_inv hc hr
    have := ih hv; simp only [RawTerm.freeBound]; omega
  | letB hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rt, rv, rb, rfl, _, _, hb⟩ := raw_inv hc hr
    have := ih hb; simp only [RawTerm.freeBound]; omega
  | proj hc _ ih =>
    intro raw hr; replace hc := cell_of_world hW hr hc
    obtain ⟨rs, rfl, hs⟩ := raw_inv hc hr
    exact ih (raw := rs) hs

/-- A world matching an engine sees no free variable in a closed term of its store. -/
theorem not_hasFree_of_matches {W : World} {en : nbe.Engine} (hw : WorldMatches W en)
    (hwf : TermStoreWF en.t.scope) (hnb : NodeOverlayOK en) {e : U32}
    (hc : TermClosed en.t e) : ¬ HasFree W e := by
  sorry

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
  sorry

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
