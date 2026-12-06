import Layered.Session.Alloc

/-!
# The physical core across the level and node builders

A builder keeps the well-formed term and level arenas and every old cell, row and display; a node builder needs its children among the live cells.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- Grown terms keep the core: the input with terms `t'` whose store, level arena and instantiation cache are well
formed, which keep every node and level cell, and whose level map is unpacked. -/
theorem InputCore.ofTerms {inp : parse.Input} {t' : term.Terms} {rows : U32 → Option env.Decl} {k : Nat}
    (hc : InputCore inp rows k) (hok : StoreOK t'.u.levels t'.scope) (hlw : LevelArenaWF t'.u.levels)
    (hinst : InstOK t') (hxN : ∀ i y, arenaCell inp.t.scope.nodes i = some y → arenaCell t'.scope.nodes i = some y)
    (hxL : ∀ i y, arenaCell inp.t.u.levels i = some y → arenaCell t'.u.levels i = some y)
    (hmap : t'.u.map.base.flat = none) : InputCore { inp with t := t' } rows k := by
  have hcl : InputCellsLe inp { inp with t := t' } :=
    ⟨fun i y hy => hxN i y hy, fun i y hy => hxL i y hy, fun _ _ h => h, fun _ d hd => ⟨d, hd⟩⟩
  obtain ⟨-, -, -, -, u5, u6, u7, u8, u9⟩ := hc.unpacked
  exact
    { rows := hc.rows
      partialShape := hc.partialShape
      keys := hc.keys
      store := hok
      levels := hlw
      inst := hinst
      unpacked := ⟨hok.terms.nodesWF.unpacked, hok.terms.metasWF.unpacked, hlw.mem.unpacked, hmap, u5, u6, u7, u8, u9⟩
      views := hc.views.congr rfl rfl
      fingerprints := hc.fingerprintsTo hcl rfl (hc.views.congr rfl rfl) hok hlw hc.keys.tables.2.1 }

/-- The term-level level builder keeps the physical core of an input. -/
theorem InputCore.termsLevel (hArc : ArcGetMutLaw) {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    {lv : level_ast.Univ} {idx : U32} (hc : InputCore inp rows k)
    (hl : term.Terms.level inp.t lv = Result.ok (idx, inp'.t)) (hinp' : inp' = { inp with t := inp'.t }) :
    InputCore inp' rows k := by
  obtain ⟨ht', hok', hlw', hinst', hxL, -⟩ := terms_level_ok hc.store hc.levels hc.inst hl
  have hu : term.Universes.level inp.t.u lv = Result.ok (idx, inp'.t.u) := by
    unfold term.Terms.level at hl
    obtain ⟨⟨i, u⟩, hu, hl⟩ := bind_eq_ok hl
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective hl)
    subst h1
    rw [← h2]
    exact hu
  have hsc : inp'.t.scope = inp.t.scope := by rw [ht']
  have he : inp'.env = inp.env := by rw [hinp']
  have hv : inp'.views = inp.views := by rw [hinp']
  have hr : inp'.root = inp.root := by rw [hinp']
  have hf : inp'.fingerprints = inp.fingerprints := by rw [hinp']
  have hcl : InputCellsLe inp inp' :=
    ⟨fun _ _ h => by rw [hsc]; exact h, fun i y hy => hxL i y hy, fun _ _ h => by rw [he]; exact h,
      fun _ d hd => ⟨d, by rw [he]; exact hd⟩⟩
  obtain ⟨u1, u2, -, -, u5, u6, u7, u8, u9⟩ := hc.unpacked
  refine
    { rows := he ▸ hc.rows
      partialShape := he ▸ hc.partialShape
      keys := he ▸ hc.keys
      store := hok'
      levels := hlw'
      inst := hinst'
      unpacked := ⟨by rw [hsc]; exact u1, by rw [hsc]; exact u2, hlw'.mem.unpacked,
        by rw [universes_level_flat hArc hu]; exact hc.unpacked.2.2.2.1, by rw [he]; exact u5, by rw [he]; exact u6,
        by rw [he]; exact u7, by rw [he]; exact u8, by rw [he]; exact u9⟩
      views := hc.views.congr hv hr
      fingerprints := hc.fingerprintsTo hcl hf (hc.views.congr hv hr) hok' hlw' (by rw [he]; exact hc.keys.tables.2.1) }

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
    (hl : NodeHandlesLive nc lc (arenaLen t.scope.nodes) nd) : ∃ raw, RawOfNode (arenaCell t.scope.nodes) nd raw := by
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
    (hlive : NodeHandlesLive nc lc (arenaLen inp.t.scope.nodes) nd)
    (hn : term.Terms.node inp.t nd = Result.ok (idx, inp'.t)) (hinp' : inp' = { inp with t := inp'.t }) :
    InputCore inp' rows k := by
  obtain ⟨raw, hraw⟩ := rawOfNode_live hc.store hlive
  obtain ⟨hok', hxN, huEq, -⟩ := terms_node_store_ok hc.store hraw hn
  have hsc : inp'.t = { inp.t with scope := inp'.t.scope } := terms_node_scope hn
  have hinst' : InstOK inp'.t := by
    obtain ⟨vals, hv, hcc⟩ := hc.inst
    refine ⟨vals, ?_, ?_⟩
    · rw [hsc]; exact hv
    · rw [hsc]; exact hcc.mono hxN (ArenaExtends.refl _)
  have he : inp'.env = inp.env := by rw [hinp']
  have hv : inp'.views = inp.views := by rw [hinp']
  have hr : inp'.root = inp.root := by rw [hinp']
  have hf : inp'.fingerprints = inp.fingerprints := by rw [hinp']
  have hcl : InputCellsLe inp inp' :=
    ⟨fun i y hy => hxN i y hy, fun _ _ h => by rw [huEq]; exact h, fun _ _ h => by rw [he]; exact h,
      fun _ d hd => ⟨d, by rw [he]; exact hd⟩⟩
  obtain ⟨-, -, -, -, u5, u6, u7, u8, u9⟩ := hc.unpacked
  refine
    { rows := he ▸ hc.rows
      partialShape := he ▸ hc.partialShape
      keys := he ▸ hc.keys
      store := hok'
      levels := by rw [huEq]; exact hc.levels
      inst := hinst'
      unpacked := ⟨hok'.terms.nodesWF.unpacked, hok'.terms.metasWF.unpacked, by rw [huEq]; exact hc.unpacked.2.2.1,
        by rw [huEq]; exact hc.unpacked.2.2.2.1, by rw [he]; exact u5, by rw [he]; exact u6,
        by rw [he]; exact u7, by rw [he]; exact u8, by rw [he]; exact u9⟩
      views := hc.views.congr hv hr
      fingerprints := hc.fingerprintsTo hcl hf (hc.views.congr hv hr) hok' (by rw [huEq]; exact hc.levels)
        (by rw [he]; exact hc.keys.tables.2.1) }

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
    (hlive : NodeHandlesLive (arenaLen inp.env.name_keys) (arenaLen inp.t.u.levels) (arenaLen inp.t.scope.nodes) nd)
    (h : parse.Input.node inp nd = Result.ok (idx, inp')) : InputCore inp' rows k := by
  obtain ⟨hn, hinp'⟩ := input_node_call h
  exact hc.termsNode hlive hn hinp'

end Layered.Session
