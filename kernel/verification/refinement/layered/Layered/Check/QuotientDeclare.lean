import Layered.Check.WorldMatches
import Layered.Check.CheckEq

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
    (h : parse.Input.check_closed inp n root = ok (.Ok ())) : TermClosed inp.t root := by
  unfold parse.Input.check_closed at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  simp only [lift, bind_ok] at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  have hcell := arena_index_cell hok.terms.metasWF hm
  rw [cast_usize_val] at hcell
  by_cases h0 : m.free = 0#u32
  · have hlt : root.val < arenaLen inp.t.scope.nodes := by
      rw [← hok.terms.len]
      exact arenaCell_some_lt hok.terms.metasWF hcell
    obtain ⟨raw, hraw⟩ := hok.terms.decodes root hlt
    have hfree := hok.terms.free root m raw hcell hraw
    rw [h0] at hfree
    exact ⟨raw, hraw, by simpa using hfree.symm⟩
  · simp only [h0, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

/-- `builtins::validate` (`builtins.rs:68-77`) accepts a declaration with a quotient name only when
it is safe. -/
theorem validate_quotient_safe {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {d : env.Decl} {nm : alloc.sync.Arc Str}
    (hname : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.names
      (UScalar.cast .Usize d.name) = ok nm)
    (hq : builtins.quotient_name nm = ok true)
    (h : builtins.validate t ev ctx d = ok (.Ok (), t')) :
    d.unsafe_ = false ∧ d.«partial» = false := by
  unfold builtins.validate at h
  simp only [env.Environment.impl.names, lift, bind_ok, hname, alloc.sync.Arc.as_ref, hq] at h
  obtain ⟨shape, _, h⟩ := bind_eq_ok h
  simp only [↓reduceIte, bind_ok] at h
  cases hu : d.unsafe_
  · cases hp : d.«partial»
    · exact ⟨rfl, rfl⟩
    · simp only [hu, hp, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
  · simp only [hu, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1

/-- An occupied cell of an in-memory arena is what indexing it returns. -/
theorem arena_index_of_cell {α : Type} {a : verified_arena.Arena α} {i : Usize} {x : α}
    (hw : InMemoryArenaWF a) (h : arenaCell a i.val = some x) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index a i = ok x := by
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
  simp only [alloc.sync.Arc.deref, lift, bind_ok]
  have ht : verified_arena.Arena.try_get a i = ok (arenaCell a i.val) := by
    rw [arena_try_get_eq_append i hw, arenaCell_eq_append hw]
  unfold verified_arena.Arena.try_get at ht
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at ht
  rw [ht, h]
  simp [core.option.Option.expect]

/-- The view of an engine whose node overlay agrees with its arena reads every occupied cell. -/
theorem view_node_cell {en : nbe.Engine} (hwf : InMemoryArenaWF en.t.scope.nodes) (hnb : NodeOverlayOK en)
    {e : U32} {n : expr_ast.Node} (hc : arenaCell en.t.scope.nodes e.val = some n) :
    nbe.View.node (engineView en) e = ok n := by
  unfold nbe.View.node
  simp only [lift, bind_ok]
  have hg : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice expr_ast.Node)
      (engineView en).nodes (UScalar.cast .Usize e) = ok ((engineView en).nodes.val[e.val]?) := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get
    simp
  rw [hg, bind_ok]
  rcases ho : (engineView en).nodes.val[e.val]? with _ | x
  · simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok, engineView]
    exact arena_index_of_cell hwf (by rw [cast_usize_val]; exact hc)
  · have := hnb _ _ ho
    rw [hc] at this
    cases this
    rfl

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
    (hwf : InMemoryArenaWF en.t.scope.nodes) (hnb : NodeOverlayOK en) {e : U32}
    (hc : TermClosed en.t e) : ¬ HasFree W e := by
  obtain ⟨raw, hr, h0⟩ := hc
  intro hf
  have := hasFree_raw_of_agree (nodes := arenaCell en.t.scope.nodes)
    (fun e' n hn => hw.node (engineView en) e' n rfl (view_node_cell hwf hnb hn)) hf hr
  omega

end Layered.Check
