import Layered.Terms.Store
import Layered.Nbe.CellViews
import ModuleTheory.Placement

/-! # Fuel for rule inspection in a physical term arena -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement
open Leap.Refinement.Terms Leap.Refinement.Fixpoint

namespace Layered.Terms

/-- The rank follows the function at an application and the body at a
lambda. Every inspected spine or lambda prefix is a segment of this path. -/
def _root_.Leap.Refinement.Terms.RawTerm.ruleDepth : RawTerm → Nat
  | .app f _ => f.ruleDepth + 1
  | .lam _ b => b.ruleDepth + 1
  | _ => 0

private theorem RawTermDenotes.occupied {nodes : Nat → Option expr_ast.Node}
    {key : U32} {tree : RawTerm} (read : RawTermDenotes nodes key tree) :
    ∃ node, nodes key.val = some node := by
  cases read <;> exact ⟨_, ‹_›⟩

private theorem RawTermDenotes.rulePath {nodes : Nat → Option expr_ast.Node}
    {key : U32} {tree : RawTerm} (read : RawTermDenotes nodes key tree) :
    ∃ slots : List U32, slots.Nodup ∧ slots.length = tree.ruleDepth + 1 ∧
      ∀ slot ∈ slots, ∃ t, RawTermDenotes nodes slot t ∧ t.ruleDepth ≤ tree.ruleDepth := by
  have extend {key : U32} {tree : RawTerm} {d : Nat} {tail : List U32}
      (read : RawTermDenotes nodes key tree) (larger : tree.ruleDepth = d + 1)
      (distinct : tail.Nodup) (len : tail.length = d + 1)
      (inspected : ∀ slot ∈ tail, ∃ t, RawTermDenotes nodes slot t ∧ t.ruleDepth ≤ d) :
      ∃ slots : List U32, slots.Nodup ∧ slots.length = tree.ruleDepth + 1 ∧
        ∀ slot ∈ slots, ∃ t, RawTermDenotes nodes slot t ∧ t.ruleDepth ≤ tree.ruleDepth := by
    refine ⟨key :: tail, .cons ?_ distinct, by simp only [List.length_cons, larger, len], ?_⟩
    · intro repeated
      obtain ⟨t, seen, bound⟩ := inspected key repeated
      cases read.functional seen
      omega
    · intro slot mem
      rcases List.mem_cons.mp mem with rfl | earlier
      · exact ⟨tree, read, Nat.le_refl _⟩
      · obtain ⟨t, seen, bound⟩ := inspected slot earlier
        exact ⟨t, seen, by omega⟩
  induction tree generalizing key with
  | app f a ihf _ =>
    cases read with
    | app atKey fn arg =>
      obtain ⟨tail, distinct, length, inspected⟩ := ihf fn
      exact extend (.app atKey fn arg) rfl distinct length inspected
  | lam t b _ ihb =>
    cases read with
    | lam atKey ty body =>
      obtain ⟨tail, distinct, length, inspected⟩ := ihb body
      exact extend (.lam atKey ty body) rfl distinct length inspected
  | _ =>
    refine ⟨[key], by simp, rfl, ?_⟩
    intro slot member
    have same := List.mem_singleton.mp member
    subst slot
    exact ⟨_, read, Nat.le_refl _⟩

/-- The path has one occupied slot per node and contains no repetitions. -/
theorem RawTermDenotes.ruleDepth_lt {nodes : verified_arena.Arena expr_ast.Node}
    (wf : InMemoryArenaWF nodes) {key : U32} {tree : RawTerm}
    (read : RawTermDenotes (arenaCell nodes) key tree) : tree.ruleDepth < arenaLen nodes := by
  obtain ⟨slots, distinct, len, inspected⟩ := RawTermDenotes.rulePath read
  have distinctValues : (slots.map (fun x : U32 => x.val)).Nodup :=
    distinct.map fun _ _ h => UScalar.eq_of_val_eq h
  have inside : slots.map (fun x : U32 => x.val) ⊆ List.range (arenaLen nodes) := by
    intro n member
    simp only [List.mem_map, List.mem_range] at member ⊢
    obtain ⟨slot, inspectedSlot, rfl⟩ := member
    obtain ⟨_, seen, _⟩ := inspected slot inspectedSlot
    obtain ⟨_, occupied⟩ := RawTermDenotes.occupied seen
    exact arenaCell_some_lt wf occupied
  have bound := distinctValues.length_le_of_subset inside
  rw [List.length_map, List.length_range, len] at bound
  omega

/-- A rank on physical slots obtained from their unique decoded term. -/
noncomputable def ruleRank (nodes : verified_arena.Arena expr_ast.Node) (index : Nat) : Nat :=
  open Classical in
  if read : ∃ (tree : RawTerm) (slot : U32), slot.val = index ∧
      RawTermDenotes (arenaCell nodes) slot tree
  then read.choose.ruleDepth
  else 0

private theorem ruleRank_eq {nodes : verified_arena.Arena expr_ast.Node}
    {key : U32} {tree : RawTerm} (read : RawTermDenotes (arenaCell nodes) key tree) :
    ruleRank nodes key.val = tree.ruleDepth := by
  have available : ∃ (t : RawTerm) (slot : U32), slot.val = key.val ∧
      RawTermDenotes (arenaCell nodes) slot t := ⟨tree, key, rfl, read⟩
  unfold ruleRank
  rw [dite_eq_left available]
  obtain ⟨slot, same, selected⟩ := available.choose_spec
  cases UScalar.eq_of_val_eq same
  rw [selected.functional read]

/-- A physical cell is decoded at its numeric handle in the same store. -/
theorem ArenasOK.decodeAt {L : verified_arena.Arena level_ast.Univ}
    {nodes : verified_arena.Arena expr_ast.Node}
    {metas : verified_arena.Arena scope_backend.Meta}
    (store : ArenasOK L nodes metas) {i : Nat} {n : expr_ast.Node}
    (atSlot : arenaCell nodes i = some n) :
    ∃ (key : U32) (tree : RawTerm), key.val = i ∧ RawTermDenotes (arenaCell nodes) key tree := by
  have below := arenaCell_some_lt store.nodesWF atSlot
  have bound := store.nodesBound
  rw [U32.max_eq] at bound
  have fits : i < 4294967296 := by omega
  let key := U32.ofNatCore i fits
  have same : key.val = i := rfl
  obtain ⟨tree, decoded⟩ := store.decodes key (by rw [same]; exact below)
  exact ⟨key, tree, same, decoded⟩

/-- Every occupied slot has bounded rank, with strict descent at the actual
function and lambda-body cells. This uses the store's decodings. -/
theorem ArenasOK.ruleRank_spec {L : verified_arena.Arena level_ast.Univ}
    {nodes : verified_arena.Arena expr_ast.Node} {metas : verified_arena.Arena scope_backend.Meta}
    (store : ArenasOK L nodes metas) :
    (∀ {i f x}, arenaCell nodes i = some (.App f x) →
      ruleRank nodes f.val < ruleRank nodes i ∧ (arenaCell nodes f.val).isSome) ∧
    (∀ {i ty b}, arenaCell nodes i = some (.Lam ty b) →
      ruleRank nodes b.val < ruleRank nodes i ∧ (arenaCell nodes b.val).isSome) ∧
    (∀ {i n}, arenaCell nodes i = some n → ruleRank nodes i < arenaLen nodes) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i f x atSlot
    obtain ⟨key, tree, rfl, read⟩ := store.decodeAt atSlot
    cases read with
    | app atKey fn arg =>
      cases Option.some.inj (atSlot.symm.trans atKey)
      rw [ruleRank_eq fn, ruleRank_eq (.app atKey fn arg)]
      obtain ⟨_, occupied⟩ := RawTermDenotes.occupied fn
      simp only [RawTerm.ruleDepth, Nat.lt_succ_self, occupied, Option.isSome_some, and_self]
    | bound h | free h | sort h | const h | lam h _ _ | pi h _ _ | letE h _ _ _
    | proj h _ | natLit h | strLit h => rw [atSlot] at h; cases h
  · intro i ty b atSlot
    obtain ⟨key, tree, rfl, read⟩ := store.decodeAt atSlot
    cases read with
    | lam atKey ty body =>
      cases Option.some.inj (atSlot.symm.trans atKey)
      rw [ruleRank_eq body, ruleRank_eq (.lam atKey ty body)]
      obtain ⟨_, occupied⟩ := RawTermDenotes.occupied body
      simp only [RawTerm.ruleDepth, Nat.lt_succ_self, occupied, Option.isSome_some, and_self]
    | bound h | free h | sort h | const h | app h _ _ | pi h _ _ | letE h _ _ _
    | proj h _ | natLit h | strLit h => rw [atSlot] at h; cases h
  · intro i n atSlot
    obtain ⟨key, tree, rfl, read⟩ := store.decodeAt atSlot
    rw [ruleRank_eq read]
    exact RawTermDenotes.ruleDepth_lt store.nodesWF read

open Leap.SessionTheory Leap.ModuleTheory

/-- The module theory uses numeric slots to represent physical and virtual
cells in one type. This is the view of a physical term node in those slots. -/
def physicalNodeV (node : expr_ast.Node) : NodeView Nat :=
  match Layered.Session.nodeV node with
  | .bound i => .bound i
  | .free f => .free f.val
  | .sort u => .sort u.val
  | .const n us => .const n.val (us.map UScalar.val)
  | .app f a => .app f.val a.val
  | .lam ty b => .lam ty.val b.val
  | .pi ty b => .pi ty.val b.val
  | .letE ty v b => .letE ty.val v.val b.val
  | .proj o field s => .proj o.val field s.val
  | .natLit k => .natLit k
  | .strLit s => .strLit s

private theorem physicalChild {nodes : Nat → Option expr_ast.Node} {key : U32} {tree : RawTerm}
    (read : RawTermDenotes nodes key tree) {cell : NodeView Nat}
    (atRoot : (nodes key.val).map physicalNodeV = some cell) {j : Nat} (child : j ∈ NodeView.children cell) :
    ((nodes j).map physicalNodeV).isSome := by
  have occupied {slot t} (r : RawTermDenotes nodes slot t) : ((nodes slot.val).map physicalNodeV).isSome := by
    obtain ⟨raw, atSlot⟩ := RawTermDenotes.occupied r
    simp [atSlot]
  cases read with
  | app atKey fn arg | lam atKey fn arg | pi atKey fn arg =>
    simp only [atKey, Option.map_some, Option.some.injEq, physicalNodeV, Layered.Session.nodeV] at atRoot
    subst cell
    simp only [NodeView.children, List.mem_cons, List.not_mem_nil, or_false] at child
    rcases child with rfl | rfl
    · exact occupied fn
    · exact occupied arg
  | letE atKey ty v body =>
    simp only [atKey, Option.map_some, Option.some.injEq, physicalNodeV, Layered.Session.nodeV] at atRoot
    subst cell
    simp only [NodeView.children, List.mem_cons, List.not_mem_nil, or_false] at child
    rcases child with rfl | rfl | rfl
    · exact occupied ty
    · exact occupied v
    · exact occupied body
  | proj atKey receiver =>
    simp only [atKey, Option.map_some, Option.some.injEq, physicalNodeV, Layered.Session.nodeV] at atRoot
    subst cell
    simp only [NodeView.children, List.mem_singleton] at child
    subst j
    exact occupied receiver
  | bound atKey | free atKey | sort atKey | const atKey | natLit atKey | strLit atKey =>
    simp only [atKey, Option.map_some, Option.some.injEq, physicalNodeV, Layered.Session.nodeV] at atRoot
    subst cell
    simp [NodeView.children] at child

/-- Supplies the occupied descendants, spine ranks and arena bound for the
physical specialization of rule placement. The virtual case uses its own
section-table traversal order. -/
theorem ArenasOK.physicalRuleRanks {L : verified_arena.Arena level_ast.Univ}
    {nodes : verified_arena.Arena expr_ast.Node} {metas : verified_arena.Arena scope_backend.Meta}
    (store : ArenasOK L nodes metas) (cells : Cells Nat)
    (nodeView : ∀ i, cells.node i = (arenaCell nodes i).map physicalNodeV)
    (nodeBound : cells.nodeCount = arenaLen nodes) {rhs : Nat}
    (root : (cells.node rhs).isSome) :
    (∀ {i}, Below cells.node NodeView.children rhs i → (cells.node i).isSome) ∧
    (∀ {i f x}, cells.node i = some (.app f x) →
      ruleRank nodes f < ruleRank nodes i ∧ (cells.node f).isSome) ∧
    (∀ {i ty b}, cells.node i = some (.lam ty b) →
      ruleRank nodes b < ruleRank nodes i ∧ (cells.node b).isSome) ∧
    (∀ {i}, Below cells.node NodeView.children rhs i → ruleRank nodes i < cells.nodeCount) := by
  have closed {i} (below : Below cells.node NodeView.children rhs i) : (cells.node i).isSome := by
    induction below with
    | root => exact root
    | child _ atCell child _ =>
      rw [nodeView] at atCell ⊢
      obtain ⟨raw, atRaw, _⟩ := Option.map_eq_some_iff.mp atCell
      obtain ⟨slot, tree, slotAt, read⟩ := store.decodeAt atRaw
      rw [← slotAt] at atCell
      exact physicalChild read atCell child
  obtain ⟨app, lam, bound⟩ := store.ruleRank_spec
  refine ⟨closed, ?_, ?_, ?_⟩
  · intro i f x atCell
    rw [nodeView] at atCell ⊢
    obtain ⟨raw, atRaw, view⟩ := Option.map_eq_some_iff.mp atCell
    cases raw <;> try cases view
    rename_i fn arg
    obtain ⟨less, occupied⟩ := app atRaw
    exact ⟨less, by simpa only [Option.isSome_map] using occupied⟩
  · intro i ty b atCell
    rw [nodeView] at atCell ⊢
    obtain ⟨raw, atRaw, view⟩ := Option.map_eq_some_iff.mp atCell
    cases raw <;> try cases view
    rename_i t body
    obtain ⟨less, occupied⟩ := lam atRaw
    exact ⟨less, by simpa only [Option.isSome_map] using occupied⟩
  · intro i below
    obtain ⟨cell, atCell⟩ := Option.isSome_iff_exists.mp (closed below)
    rw [nodeView] at atCell
    obtain ⟨raw, atRaw, _⟩ := Option.map_eq_some_iff.mp atCell
    rw [nodeBound]
    exact bound atRaw

end Layered.Terms
