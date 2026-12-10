import Layered.Terms.Push

/-!
# Structural comparison of stored terms (`verified_structural::same`)

`verified_structural::same` walks two handles of the packed term store in lockstep, descending
through binders, `Let` and `Proj` nodes read through `Storage::view_node` and comparing every
other pair of cells with `Storage::nodes_equal`. Its `true` answer means the two handles decode,
through `termCell`, to the same raw term (`same_true`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Models

namespace Layered.Terms

/-- The raw term a cell holding `l` decodes to, one constructor deep. -/
def RawOfNode (nodes : Nat → Option expr_ast.Node) (l : expr_ast.Node) (ra : RawTerm) : Prop :=
  match l with
  | .Bound i => ra = .bound i.val
  | .Free f => ra = .free f
  | .«Sort» u => ra = .sort u
  | .Const n us => ra = .const n (UniverseArgs.toList us)
  | .App x y => ∃ rx ry, ra = .app rx ry ∧ RawTermDenotes nodes x rx ∧ RawTermDenotes nodes y ry
  | .Lam x y => ∃ rx ry, ra = .lam rx ry ∧ RawTermDenotes nodes x rx ∧ RawTermDenotes nodes y ry
  | .Pi x y => ∃ rx ry, ra = .pi rx ry ∧ RawTermDenotes nodes x rx ∧ RawTermDenotes nodes y ry
  | .Let x y z => ∃ rx ry rz, ra = .letE rx ry rz ∧ RawTermDenotes nodes x rx ∧
      RawTermDenotes nodes y ry ∧ RawTermDenotes nodes z rz
  | .Proj n i x => ∃ rx, ra = .proj n i rx ∧ RawTermDenotes nodes x rx
  | .Nat k => ra = .natLit k.val
  | .Str t => ra = .strLit t

/-- A term with a raw reading has a node. -/
theorem rawTermDenotes_cell {nodes : Nat → Option expr_ast.Node} {e : U32} {r : RawTerm}
    (h : RawTermDenotes nodes e r) : ∃ x, nodes e.val = some x := by
  cases h <;> exact ⟨_, by assumption⟩

theorem raw_inv {nodes : Nat → Option expr_ast.Node} {a : U32} {l : expr_ast.Node} {ra : RawTerm}
    (hl : nodes a.val = some l) (h : RawTermDenotes nodes a ra) : RawOfNode nodes l ra := by
  cases h with
  | bound h1 => rw [hl] at h1; cases h1; rfl
  | free h1 => rw [hl] at h1; cases h1; rfl
  | sort h1 => rw [hl] at h1; cases h1; rfl
  | const h1 => rw [hl] at h1; cases h1; rfl
  | app h1 hx hy => rw [hl] at h1; cases h1; exact ⟨_, _, rfl, hx, hy⟩
  | lam h1 hx hy => rw [hl] at h1; cases h1; exact ⟨_, _, rfl, hx, hy⟩
  | pi h1 hx hy => rw [hl] at h1; cases h1; exact ⟨_, _, rfl, hx, hy⟩
  | letE h1 hx hy hz => rw [hl] at h1; cases h1; exact ⟨_, _, _, rfl, hx, hy, hz⟩
  | proj h1 hx => rw [hl] at h1; cases h1; exact ⟨_, rfl, hx⟩
  | natLit h1 => rw [hl] at h1; cases h1; rfl
  | strLit h1 => rw [hl] at h1; cases h1; rfl

/-- Cells holding `NodeSame` nodes decode to the same raw term. -/
theorem nodeSame_raw {nodes : Nat → Option expr_ast.Node} {a b : U32} {l r : expr_ast.Node}
    {ra rb : RawTerm} (hl : nodes a.val = some l) (hr : nodes b.val = some r) (hs : NodeSame l r)
    (hra : RawTermDenotes nodes a ra) (hrb : RawTermDenotes nodes b rb) : ra = rb := by
  have ia := raw_inv hl hra
  have ib := raw_inv hr hrb
  cases l <;> cases r <;> simp only [NodeSame] at hs <;> simp only [RawOfNode] at ia ib
  all_goals first
    | (subst ia; subst ib; subst hs; rfl)
    | (obtain ⟨rx, ry, rfl, hx, hy⟩ := ia
       obtain ⟨ru, rv, rfl, hu, hv⟩ := ib
       obtain ⟨rfl, rfl⟩ := hs
       rw [hx.functional hu, hy.functional hv])
    | (obtain ⟨rx, ry, rz, rfl, hx, hy, hz⟩ := ia
       obtain ⟨ru, rv, rw, rfl, hu, hv, hw⟩ := ib
       obtain ⟨rfl, rfl, rfl⟩ := hs
       rw [hx.functional hu, hy.functional hv, hz.functional hw])
    | (obtain ⟨rx, rfl, hx⟩ := ia
       obtain ⟨ru, rfl, hu⟩ := ib
       obtain ⟨rfl, rfl, rfl⟩ := hs
       rw [hx.functional hu])
    | (obtain ⟨rfl, hus⟩ := hs; subst ia; subst ib; rw [hus])
    | (subst ia; subst ib; rw [hs])

/-! ### Reading a cell (`Storage::view_node`) -/

theorem array_index_usize_getElem? {α : Type} {n : Usize} {a : Std.Array α n} {i : Usize} {x : α}
    (h : Std.Array.index_usize a i = ok x) : a.val[i.val]? = some x := by
  unfold Std.Array.index_usize at h
  split at h
  · exact (vis_not_ok h).elim
  · rename_i y hy
    cases Result.ok_injective h
    simpa using hy

/-- `Storage::view_node`: a binder, `Let` or `Proj` view lists the children of the node the handle's
term cell holds. -/
theorem view_node_spec {sc : scope_backend.Storage} {e : U32} {nv : scope_backend.NodeView}
    (h : scope_backend.Storage.view_node sc e = ok nv) :
    match nv with
    | .App x y => termCell sc e.val = some (.App x y)
    | .Lam x y => termCell sc e.val = some (.Lam x y)
    | .Pi x y => termCell sc e.val = some (.Pi x y)
    | .Let x y z => termCell sc e.val = some (.Let x y z)
    | .Proj n i x => termCell sc e.val = some (.Proj n i x)
    | _ => True := by
  unfold scope_backend.Storage.view_node scope_backend.Storage.view_packed
    scope_backend.PackedNode.decode_view at h
  simp only [lift, bind_ok] at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have hcell : arenaCell sc.packed e.val = some p := by
    have := arenaCell_of_index (α := scope_backend.PackedNode) hp
    rwa [cast_usize_val] at this
  cases hk : p.kind <;> simp only [hk] at h
  case Bound | Free | «Sort» | Const | Nat | Str => cases Result.ok_injective h; trivial
  case App | Lam | Pi =>
    cases Result.ok_injective h
    simp only [termCell_eq, hcell, Option.bind_some, packedTerm, hk]
  case Let | Proj =>
    obtain ⟨arr, harr, h⟩ := bind_eq_ok h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨w, hw, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
      at harr
    simp only [lift, bind_ok] at harr
    have hx := arenaCell_of_index (a := sc.extra) harr
    rw [cast_usize_val] at hx
    have hv' := array_index_usize_getElem? hv
    have hw' := array_index_usize_getElem? hw
    simp only [termCell_eq, hcell, Option.bind_some, packedTerm, hk, hx, Option.bind_eq_bind]
    simp only [show (0#usize : Usize).val = 0 from rfl, show (1#usize : Usize).val = 1 from rfl]
      at hv' hw'
    simp only [hv', hw', Option.bind_some]

/-! ### Comparing two cells (`Storage::nodes_equal`) -/

theorem packedKind_ne_false {k k' : scope_backend.PackedKind}
    (h : core.cmp.PartialEq.ne.trait_default scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind
      k k' = ok false) : k = k' := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  cases c with
  | true => exact packedKind_eq_true hc
  | false => simp at h

/-- The pooled-argument comparison of two `Const` cells reads `level_args[oa + 1 + j]` and
`level_args[ob + 1 + j]` for each remaining `j`; each read lands below `WIDE_BIT`, so the `usize`
offsets never wrap. -/
theorem nodes_equal_loop_spec {s : scope_backend.Storage} {oa ob la : Usize}
    (hwf : ArenaWF s.level_args) (hbound : arenaLen s.level_args < 2 ^ 31) :
    ∀ (k : Nat) (i : Usize), la.val - i.val = k → oa.val + 1 + i.val ≤ arenaLen s.level_args →
      ob.val + 1 + i.val ≤ arenaLen s.level_args →
      scope_backend.Storage.nodes_equal_loop s oa ob la i = ok (.inr ()) →
      ∀ j, i.val ≤ j → j < la.val →
        arenaCell s.level_args (oa.val + 1 + j) = arenaCell s.level_args (ob.val + 1 + j) := by
  sorry

private theorem list_mapM_congr {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons, h x (by simp), list_mapM_congr xs (fun y hy => h y (by simp [hy]))]

/-- `Storage::nodes_equal` (`scope_backend.rs`): `true` means the two handles' term cells hold
`NodeSame` nodes. -/
theorem nodes_equal_true {sc : scope_backend.Storage} (hwf : TermStoreWF sc) {a b : U32}
    (h : scope_backend.Storage.nodes_equal sc a b = ok true) {l r : expr_ast.Node}
    (hl : termCell sc a.val = some l) (hr : termCell sc b.val = some r) : NodeSame l r := by
  sorry

/-! ### Structural comparison (`verified_structural::same`) -/

/-- `verified_structural::same` (`verified_structural.rs`): `true` means the two handles decode to
the same raw term. -/
theorem same_true (sc : scope_backend.Storage) (hwf : TermStoreWF sc) :
    ∀ (a b : U32) (r : Bool), verified_structural.same sc a b = ok r → r = true →
      ∀ ra rb, RawTermDenotes (termCell sc) a ra → RawTermDenotes (termCell sc) b rb →
        ra = rb := by
  partial_induct verified_structural.same
  intro loop ih a b r h hr ra rb hra hrb
  dsimp only at h
  split at h
  · rename_i hab
    subst hab
    exact hra.functional hrb
  · obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
    obtain ⟨nv1, hnv1, h⟩ := bind_eq_ok h
    have hl := view_node_spec hnv
    have hrc := view_node_spec hnv1
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have key : (∃ x y u v, s = .inl (x, y, u, v) ∧
        ((termCell sc a.val = some (.App x y) ∧ termCell sc b.val = some (.App u v)) ∨
          (termCell sc a.val = some (.Lam x y) ∧ termCell sc b.val = some (.Lam u v)) ∨
          (termCell sc a.val = some (.Pi x y) ∧ termCell sc b.val = some (.Pi u v)))) ∨
      (∃ b1, s = .inr b1 ∧ (b1 = true →
        (∃ x y z u v w, termCell sc a.val = some (.Let x y z) ∧
          termCell sc b.val = some (.Let u v w) ∧ loop x u = ok true ∧
          loop y v = ok true ∧ loop z w = ok true) ∨
        (∃ n i x m j y, termCell sc a.val = some (.Proj n i x) ∧
          termCell sc b.val = some (.Proj m j y) ∧ n = m ∧ i = j ∧ loop x y = ok true) ∨
        scope_backend.Storage.nodes_equal sc a b = ok true)) := by
      cases nv <;> simp only at hl hs <;> cases nv1 <;> simp only at hrc hs
      all_goals first
        | (cases Result.ok_injective hs
           first
             | exact .inl ⟨_, _, _, _, rfl, .inl ⟨hl, hrc⟩⟩
             | exact .inl ⟨_, _, _, _, rfl, .inr (.inl ⟨hl, hrc⟩)⟩
             | exact .inl ⟨_, _, _, _, rfl, .inr (.inr ⟨hl, hrc⟩)⟩)
        | (obtain ⟨b1, hb1, hs⟩ := bind_eq_ok hs
           cases Result.ok_injective hs
           exact .inr ⟨_, rfl, fun hb => .inr (.inr (hb ▸ hb1))⟩)
        | (obtain ⟨c1, hc1, hs⟩ := bind_eq_ok hs
           cases c1 with
           | false => cases Result.ok_injective hs; exact .inr ⟨_, rfl, fun hb => by cases hb⟩
           | true =>
             obtain ⟨c2, hc2, hs⟩ := bind_eq_ok hs
             cases c2 with
             | false => cases Result.ok_injective hs; exact .inr ⟨_, rfl, fun hb => by cases hb⟩
             | true =>
               obtain ⟨c3, hc3, hs⟩ := bind_eq_ok hs
               cases Result.ok_injective hs
               exact .inr ⟨_, rfl, fun hb => .inl ⟨_, _, _, _, _, _, hl, hrc, hc1, hc2, hb ▸ hc3⟩⟩)
        | (split at hs
           · rename_i hnm
             split at hs
             · rename_i hij
               obtain ⟨c3, hc3, hs⟩ := bind_eq_ok hs
               cases Result.ok_injective hs
               exact .inr ⟨_, rfl, fun hb => .inr (.inl ⟨_, _, _, _, _, _, hl, hrc, hnm, hij, hb ▸ hc3⟩)⟩
             · cases Result.ok_injective hs; exact .inr ⟨_, rfl, fun hb => by cases hb⟩
           · cases Result.ok_injective hs; exact .inr ⟨_, rfl, fun hb => by cases hb⟩)
    rcases key with ⟨x, y, u, v, rfl, hk⟩ | ⟨b1, rfl, hb⟩
    · obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
      cases c1 with
      | false => cases Result.ok_injective h; cases hr
      | true =>
        subst hr
        rcases hk with ⟨hla, hlb⟩ | ⟨hla, hlb⟩ | ⟨hla, hlb⟩
        all_goals
          obtain ⟨rx, ry, rfl, hx, hy⟩ := raw_inv hla hra
          obtain ⟨ru, rv, rfl, hu, hv⟩ := raw_inv hlb hrb
          rw [ih _ _ _ hc1 rfl _ _ hx hu, ih _ _ _ h rfl _ _ hy hv]
    · cases Result.ok_injective h
      rcases hb hr with ⟨x, y, z, u, v, w, hla, hlb, h1, h2, h3⟩ |
        ⟨n, i, x, m, j, y, hla, hlb, rfl, rfl, h1⟩ | hsame
      · obtain ⟨rx, ry, rz, rfl, hx, hy, hz⟩ := raw_inv hla hra
        obtain ⟨ru, rv, rw, rfl, hu, hv, hw⟩ := raw_inv hlb hrb
        rw [ih _ _ _ h1 rfl _ _ hx hu, ih _ _ _ h2 rfl _ _ hy hv, ih _ _ _ h3 rfl _ _ hz hw]
      · obtain ⟨rx, rfl, hx⟩ := raw_inv hla hra
        obtain ⟨ru, rfl, hu⟩ := raw_inv hlb hrb
        rw [ih _ _ _ h1 rfl _ _ hx hu]
      · obtain ⟨l, hla⟩ := rawTermDenotes_cell hra
        obtain ⟨r, hlb⟩ := rawTermDenotes_cell hrb
        exact nodeSame_raw hla hlb (nodes_equal_true hwf hsame hla hlb) hra hrb

#print axioms nodes_equal_true
#print axioms same_true

end Layered.Terms
