import Layered.Session.Alloc

/-!
# The physical core across the level and node builders

A builder appends at most one cell at the old length, holding the requested level or a node structurally equal to the requested one; the call's live handles bound its references, and every old cell, row and display is kept.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- After interning a level each level cell is an old cell or the level at the old length. -/
theorem level_store_intern_cells {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32} {node : level_ast.Univ} {idx : U32}
    (hw : LevelArenaWF source)
    (h : verified_level_store.intern source hints node = Result.ok (some idx, source', hints')) :
    ∀ j x, arenaCell source' j = some x → arenaCell source j = some x ∨ (j = arenaLen source ∧ x = node) := by
  unfold verified_level_store.intern at h
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  have hlen' := arena_len_spec hw.mem hlen
  obtain ⟨bf, _, h⟩ := bind_eq_ok h
  cases bf with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr t =>
      cases Result.ok_injective h
      cases o with
      | none => simp at hs
      | some hit =>
        simp only [lift, bind_ok] at hs
        obtain ⟨o1, _, hs⟩ := bind_eq_ok hs
        cases o1 with
        | none => simp at hs
        | some old =>
          simp only [Aeneas.Std.bind_assoc] at hs
          obtain ⟨bs, _, hs⟩ := bind_eq_ok hs
          cases bs with
          | false => simp at hs
          | true =>
            simp only [↓reduceIte, bind_ok] at hs
            cases Result.ok_injective hs
            exact fun _ _ hx => .inl hx
    | inl _ =>
      dsimp only at h
      split at h
      · simp at h
      · next hneMax =>
        simp only [lift, bind_ok] at h
        split at h
        · simp at h
        · obtain ⟨source1, hpush, h⟩ := bind_eq_ok h
          obtain ⟨hints1, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have hbound : arenaLen source < Usize.max := by
            rw [← hlen']
            have hmax : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
            have hle : len.val ≤ Usize.max := by scalar_tac
            have hne : len.val ≠ Usize.max := fun heq =>
              hneMax (UScalar.eq_of_val_eq (heq.trans hmax.symm))
            omega
          obtain ⟨-, -, -, hcases⟩ := level_arena_push_spec hw.mem hbound hpush
          intro j x hj
          rcases hcases j x hj with ⟨rfl, rfl⟩ | hold
          · exact .inr ⟨rfl, rfl⟩
          · exact .inl hold

theorem universes_level_cells {u u' : term.Universes} {node : level_ast.Univ} {r : U32} (hw : LevelArenaWF u.levels)
    (h : term.Universes.level u node = Result.ok (r, u')) :
    ∀ j x, arenaCell u'.levels j = some x → arenaCell u.levels j = some x ∨ (j = arenaLen u.levels ∧ x = node) := by
  unfold term.Universes.level at h
  obtain ⟨⟨o, a', m'⟩, hint, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  cases o with
  | none => simp [core.option.Option.expect, ofOption] at hi1
  | some idx =>
    simp only [core.option.Option.expect, ofOption] at hi1
    have hidx : idx = i1 := Result.ok_injective hi1
    subst hidx
    cases Result.ok_injective h
    exact level_store_intern_cells hw hint

/-- The universe cells a universe cell refers to, against the live handles of a level call. -/
theorem univ_live_children {nc lc : Nat} {u : level_ast.Univ} (h : UnivHandlesLive nc lc u) :
    ∀ c ∈ univChildren u, c.val < lc := by
  cases u <;> simp_all [univChildren, UnivHandlesLive]

theorem nodeLevelsOK_mono {P Q : U32 → Prop} (hPQ : ∀ l, P l → Q l) {nd : expr_ast.Node}
    (h : NodeLevelsOK P nd) : NodeLevelsOK Q nd := by
  cases nd with
  | «Sort» l => exact hPQ l h
  | Const _ us => exact fun l hl => hPQ l (h l hl)
  | _ => trivial

/-- The term-level level builder keeps the physical core of an input when its handles are live. -/
theorem InputCore.termsLevel (hArc : ArcGetMutLaw) {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    {lv : level_ast.Univ} {idx : U32} (hc : InputCore inp rows k)
    (hlive : UnivHandlesLive (arenaLen inp.env.name_keys) (arenaLen inp.t.u.levels) lv)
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
  have hcells := universes_level_cells hc.levels hu
  have hsc : inp'.t.scope = inp.t.scope := by rw [ht']
  have he : inp'.env = inp.env := by rw [hinp']
  have hv : inp'.views = inp.views := by rw [hinp']
  have hr : inp'.root = inp.root := by rw [hinp']
  have hf : inp'.fingerprints = inp.fingerprints := by rw [hinp']
  have hlen : ∀ i, i < arenaLen inp.t.u.levels → i < arenaLen inp'.t.u.levels := fun i hi => by
    obtain ⟨y, hy⟩ := arenaCell_of_lt hc.levels.mem hi
    exact arenaCell_some_lt hlw'.mem (hxL i y hy)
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
      refs :=
        { nodeNames := fun e nd hn m hm => by
            rw [he]; exact hc.refs.nodeNames e nd (by rw [← hsc]; exact hn) m hm
          nodeLevels := fun e nd hn =>
            nodeLevelsOK_mono (fun l hl => hlen _ hl) (hc.refs.nodeLevels e nd (by rw [← hsc]; exact hn))
          nodeOrder := fun e nd hn => hc.refs.nodeOrder e nd (by rw [← hsc]; exact hn)
          univNames := fun l p hl => by
            rw [he]
            rcases hcells l _ hl with hold | ⟨-, hx⟩
            · exact hc.refs.univNames l p hold
            · subst hx; exact hlive
          univOrder := fun l u' hl c hcm => by
            rcases hcells l _ hl with hold | ⟨rfl, hx⟩
            · exact hc.refs.univOrder l u' hold c hcm
            · subst hx; exact univ_live_children hlive c hcm }
      views := hc.views.congr hv hr
      fingerprints := hc.fingerprints.mono hcl hf }

/-- The level builder keeps the physical core of an input when its handles are live. -/
theorem InputCore.level (hArc : ArcGetMutLaw) {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    {lv : level_ast.Univ} {idx : U32} (hc : InputCore inp rows k)
    (hlive : UnivHandlesLive (arenaLen inp.env.name_keys) (arenaLen inp.t.u.levels) lv)
    (h : parse.Input.level inp lv = Result.ok (idx, inp')) : InputCore inp' rows k := by
  have hStep : term.Terms.level inp.t lv = Result.ok (idx, inp'.t) ∧ inp' = { inp with t := inp'.t } := by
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
  obtain ⟨hl, hinp'⟩ := hStep
  exact hc.termsLevel hArc hlive hl hinp'

/-- Structurally equal nodes have the same references. -/
theorem nodeSame_refs {a b : expr_ast.Node} (h : NodeSame a b) :
    nodeConsts a = nodeConsts b ∧ nodeChildren a = nodeChildren b ∧ ∀ P, NodeLevelsOK P a ↔ NodeLevelsOK P b := by
  cases a <;> cases b <;> simp_all [NodeSame, nodeConsts, nodeChildren, NodeLevelsOK]

/-- The references of a node with live handles. -/
theorem node_live_refs {nc lc ec : Nat} {nd : expr_ast.Node} (h : NodeHandlesLive nc lc ec nd) :
    (∀ n ∈ nodeConsts nd, n.val < nc) ∧ (∀ c ∈ nodeChildren nd, c.val < ec) ∧
      NodeLevelsOK (fun l => l.val < lc) nd := by
  cases nd with
  | Const n us =>
    obtain ⟨hn, -, hus⟩ := h
    refine ⟨by simpa [nodeConsts] using hn, by simp [nodeChildren], fun l hl => ?_⟩
    cases us with
    | none => simp [UniverseArgs.toList] at hl
    | some v => exact hus l hl
  | _ => simp_all [NodeHandlesLive, nodeConsts, nodeChildren, NodeLevelsOK]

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
    {nd : expr_ast.Node} {idx : U32} (hc : InputCore inp rows k)
    (hlive : NodeHandlesLive (arenaLen inp.env.name_keys) (arenaLen inp.t.u.levels) (arenaLen inp.t.scope.nodes) nd)
    (hn : term.Terms.node inp.t nd = Result.ok (idx, inp'.t)) (hinp' : inp' = { inp with t := inp'.t }) :
    InputCore inp' rows k := by
  obtain ⟨raw, hraw⟩ := rawOfNode_live hc.store hlive
  obtain ⟨hok', hxN, huEq, -⟩ := terms_node_store_ok hc.store hraw hn
  obtain ⟨-, -, -, ⟨old, hold, hsame⟩, hxM, hnew⟩ := terms_node_spec hc.store.terms.wf hn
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
  have hcells : ∀ e x, arenaCell inp'.t.scope.nodes e = some x →
      arenaCell inp.t.scope.nodes e = some x ∨ (arenaLen inp.t.scope.nodes ≤ e ∧ NodeSame x nd) := by
    intro e x hx
    rcases Nat.lt_or_ge e (arenaLen inp.t.scope.nodes) with hlt | hge
    · obtain ⟨y, hy⟩ := arenaCell_of_lt hc.store.terms.nodesWF hlt
      rw [hxN e y hy] at hx
      cases hx
      exact .inl hy
    · have he' := hnew e hge (arenaCell_some_lt hok'.terms.nodesWF hx)
      subst he'
      rw [hold] at hx
      cases hx
      exact .inr ⟨hge, hsame⟩
  obtain ⟨hlN, hlC, hlL⟩ := node_live_refs hlive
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
      refs :=
        { nodeNames := fun e x hx m hm => by
            rw [he]
            rcases hcells e x hx with hold | ⟨-, hs⟩
            · exact hc.refs.nodeNames e x hold m hm
            · exact hlN m ((nodeSame_refs hs).1 ▸ hm)
          nodeLevels := fun e x hx => by
            rw [huEq]
            rcases hcells e x hx with hold | ⟨-, hs⟩
            · exact hc.refs.nodeLevels e x hold
            · exact ((nodeSame_refs hs).2.2 _).mpr hlL
          nodeOrder := fun e x hx c hcm => by
            rcases hcells e x hx with hold | ⟨hge, hs⟩
            · exact hc.refs.nodeOrder e x hold c hcm
            · have := hlC c ((nodeSame_refs hs).2.1 ▸ hcm); omega
          univNames := fun l p hl => by
            rw [he]; exact hc.refs.univNames l p (by rw [← huEq]; exact hl)
          univOrder := fun l u' hl => hc.refs.univOrder l u' (by rw [← huEq]; exact hl) }
      views := hc.views.congr hv hr
      fingerprints := hc.fingerprints.mono hcl hf }

/-- The node builder keeps the physical core of an input when its handles are live. -/
theorem InputCore.node {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    {nd : expr_ast.Node} {idx : U32} (hc : InputCore inp rows k)
    (hlive : NodeHandlesLive (arenaLen inp.env.name_keys) (arenaLen inp.t.u.levels) (arenaLen inp.t.scope.nodes) nd)
    (h : parse.Input.node inp nd = Result.ok (idx, inp')) : InputCore inp' rows k := by
  have hStep : term.Terms.node inp.t nd = Result.ok (idx, inp'.t) ∧ inp' = { inp with t := inp'.t } := by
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
  obtain ⟨hn, hinp'⟩ := hStep
  exact hc.termsNode hlive hn hinp'

end Layered.Session
