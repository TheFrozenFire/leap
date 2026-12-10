import Layered.Session.Alloc
import Layered.Check.TermsPrivExt

/-!
# The physical core across the level and node builders

A builder keeps the well-formed term and level arenas and every old cell, row and display; a node builder needs its children among the live cells.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- Grown terms keep the core: the input with terms `t'` whose store, level arena and instantiation cache are well
formed, which grow only the term/level arena tails (`TermArenaGrowth`), keep every node and level cell, and whose level
map is unpacked. -/
theorem InputCore.ofTerms {inp : parse.Input} {t' : term.Terms} {rows : U32 → Option env.Decl} {k : Nat}
    (hc : InputCore inp rows k) (hok : StoreOK t'.u.levels t'.scope) (hlw : LevelArenaWF t'.u.levels)
    (hinst : InstOK t') (hxN : ∀ i y, termCell inp.t.scope i = some y → termCell t'.scope i = some y)
    (hxL : ∀ i y, arenaCell inp.t.u.levels i = some y → arenaCell t'.u.levels i = some y)
    (hgrow : TermArenaGrowth inp.t t')
    (hmap : t'.u.map.base.flat = none) : InputCore { inp with t := t' } rows k := by
  sorry

/-- The term-level level builder keeps the physical core of an input. -/
theorem InputCore.termsLevel (hArc : ArcGetMutLaw) {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    {lv : level_ast.Univ} {idx : U32} (hc : InputCore inp rows k)
    (hl : term.Terms.level inp.t lv = Result.ok (idx, inp'.t)) (hinp' : inp' = { inp with t := inp'.t }) :
    InputCore inp' rows k := by
  sorry

theorem input_level_call {inp inp' : parse.Input} {lv : level_ast.Univ} {idx : U32}
    (h : parse.Input.level inp lv = Result.ok (idx, inp')) :
    term.Terms.level inp.t lv = Result.ok (idx, inp'.t) ∧ inp' = { inp with t := inp'.t } := by
  unfold parse.Input.level at h
  cases lv with
  | Zero =>
    obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨ht', rfl⟩
  | Param nm =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨ht', rfl⟩
  | Succ _ | Max _ _ | IMax _ _ =>
    obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨ht', rfl⟩

/-- The level builder keeps the physical core of an input. -/
theorem InputCore.level (hArc : ArcGetMutLaw) {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    {lv : level_ast.Univ} {idx : U32} (hc : InputCore inp rows k)
    (h : parse.Input.level inp lv = Result.ok (idx, inp')) : InputCore inp' rows k := by
  obtain ⟨hl, hinp'⟩ := input_level_call h
  exact hc.termsLevel hArc hl hinp'

/-- A node with live children decodes over the existing cells. -/
theorem rawOfNode_live {t : term.Terms} (hok : StoreOK t.u.levels t.scope) {nc lc : Nat} {nd : expr_ast.Node}
    (hl : NodeHandlesLive nc lc (termLen t.scope) nd) : ∃ raw, RawOfNode (termCell t.scope) nd raw := by
  have hd := hok.terms.decodes
  cases nd with
  | Bound _ => exact ⟨_, rfl⟩
  | Free _ => exact ⟨_, rfl⟩
  | «Sort» _ => exact ⟨_, rfl⟩
  | Const _ _ => exact ⟨_, rfl⟩
  | Nat _ => exact ⟨_, rfl⟩
  | Str _ => exact ⟨_, rfl⟩
  | App x y =>
    obtain ⟨rx, hx⟩ := hd x hl.1
    obtain ⟨ry, hy⟩ := hd y hl.2
    exact ⟨_, rx, ry, rfl, hx, hy⟩
  | Lam x y =>
    obtain ⟨rx, hx⟩ := hd x hl.1
    obtain ⟨ry, hy⟩ := hd y hl.2
    exact ⟨_, rx, ry, rfl, hx, hy⟩
  | Pi x y =>
    obtain ⟨rx, hx⟩ := hd x hl.1
    obtain ⟨ry, hy⟩ := hd y hl.2
    exact ⟨_, rx, ry, rfl, hx, hy⟩
  | Let x y z =>
    obtain ⟨rx, hx⟩ := hd x hl.1
    obtain ⟨ry, hy⟩ := hd y hl.2.1
    obtain ⟨rz, hz⟩ := hd z hl.2.2
    exact ⟨_, rx, ry, rz, rfl, hx, hy, hz⟩
  | Proj _ _ x =>
    obtain ⟨rx, hx⟩ := hd x hl.2
    exact ⟨_, rx, rfl, hx⟩

/-- The term-level node builder keeps the physical core of an input when its handles are live. -/
theorem InputCore.termsNode {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    {nd : expr_ast.Node} {idx : U32} (hc : InputCore inp rows k) {nc lc : Nat}
    (hlive : NodeHandlesLive nc lc (termLen inp.t.scope) nd)
    (hn : term.Terms.node inp.t nd = Result.ok (idx, inp'.t)) (hinp' : inp' = { inp with t := inp'.t }) :
    InputCore inp' rows k := by
  sorry

theorem input_node_call {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32}
    (h : parse.Input.node inp nd = Result.ok (idx, inp')) :
    term.Terms.node inp.t nd = Result.ok (idx, inp'.t) ∧ inp' = { inp with t := inp'.t } := by
  unfold parse.Input.node at h
  cases nd with
  | Const _ _ | Proj _ _ _ =>
    simp only [bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨i', t'⟩, ht', h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨ht', rfl⟩
  | Bound _ | Free _ | «Sort» _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Nat _ | Str _ =>
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    obtain ⟨⟨i', t'⟩, ht', hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨ht', rfl⟩

/-- The node builder keeps the physical core of an input when its handles are live. -/
theorem InputCore.node {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    {nd : expr_ast.Node} {idx : U32} (hc : InputCore inp rows k)
    (hlive : NodeHandlesLive (arenaLen inp.env.name_keys) (arenaLen inp.t.u.levels) (termLen inp.t.scope) nd)
    (h : parse.Input.node inp nd = Result.ok (idx, inp')) : InputCore inp' rows k := by
  obtain ⟨hn, hinp'⟩ := input_node_call h
  exact hc.termsNode hlive hn hinp'

end Layered.Session
