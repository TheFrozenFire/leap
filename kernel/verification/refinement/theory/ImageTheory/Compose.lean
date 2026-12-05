module

public import ImageTheory.Companion

/-!
# Composing placements (B1)

Relocations compose, and so do the placed trees, rows, references and quotient captures through an
intermediate placement: the reads of a virtual push from its origin's home are the source push's
reads from the home followed by the companion's reads from the source push.
-/

@[expose] public section

namespace Leap.ImageTheory

open Leap.SessionTheory Leap.ModuleTheory Metalean Metalean.Checker.Value Layered.Check

/-- `σ` after `ρ`. -/
def _root_.Leap.ModuleTheory.Reloc.comp (σ ρ : Reloc) : Reloc :=
  ⟨σ.decl ∘ ρ.decl, σ.name ∘ ρ.name, σ.node ∘ ρ.node, σ.level ∘ ρ.level⟩

theorem _root_.Leap.ModuleTheory.LevelView.reloc_comp (σ ρ : Reloc) (lv : LevelView Nat) :
    LevelView.reloc (σ.comp ρ) lv = LevelView.reloc σ (LevelView.reloc ρ lv) := by
  cases lv <;> rfl

theorem _root_.Leap.ModuleTheory.NodeView.reloc_comp (σ ρ : Reloc) (cell : NodeView Nat) :
    NodeView.reloc (σ.comp ρ) cell = NodeView.reloc σ (NodeView.reloc ρ cell) := by
  cases cell <;> simp [NodeView.reloc, Reloc.comp, List.map_map]

theorem _root_.Leap.ModuleTheory.NodeView.children_reloc (ρ : Reloc) (cell : NodeView Nat) :
    NodeView.children (NodeView.reloc ρ cell) = (NodeView.children cell).map ρ.node := by
  cases cell <;> rfl

theorem _root_.Leap.ModuleTheory.NodeView.levels_reloc (ρ : Reloc) (cell : NodeView Nat) :
    NodeView.levels (NodeView.reloc ρ cell) = (NodeView.levels cell).map ρ.level := by
  cases cell <;> rfl

theorem _root_.Leap.ModuleTheory.LevelView.children_reloc (ρ : Reloc) (lv : LevelView Nat) :
    LevelView.children (LevelView.reloc ρ lv) = (LevelView.children lv).map ρ.level := by
  cases lv <;> rfl

/-- A level tree placed node by node is reached along the placed paths. -/
theorem _root_.Leap.ModuleTheory.LevelsPlaced.below {a b : Cells Nat} {ρ : Reloc} {u : Nat}
    (h : ∀ v lv, Below a.level LevelView.children u v → a.level v = some lv →
      b.level (ρ.level v) = some (LevelView.reloc ρ lv))
    {v : Nat} (hv : Below a.level LevelView.children u v) :
    Below b.level LevelView.children (ρ.level u) (ρ.level v) := by
  induction hv with
  | root => exact .root
  | @child i j lv hi hlv hj ih =>
    refine .child ih (h i lv hi hlv) ?_
    rw [LevelView.children_reloc]
    exact List.mem_map_of_mem hj

/-- A placed term tree is reached along the placed paths. -/
theorem _root_.Leap.ModuleTheory.TreePlaced.below {a b : Cells Nat} {ρ : Reloc} {root : Nat} (p : TreePlaced a b ρ root)
    {i : Nat} (hi : Below a.node NodeView.children root i) :
    Below b.node NodeView.children (ρ.node root) (ρ.node i) := by
  induction hi with
  | root => exact .root
  | @child i j cell hi hcell hj ih =>
    refine .child ih (p.node hi hcell) ?_
    rw [NodeView.children_reloc]
    exact List.mem_map_of_mem hj

theorem _root_.Leap.ModuleTheory.TreePlaced.trans {a b c : Cells Nat} {ρ σ : Reloc} {root : Nat}
    (p : TreePlaced a b ρ root) (q : TreePlaced b c σ (ρ.node root)) :
    TreePlaced a c (σ.comp ρ) root where
  node hi hcell := by
    rw [NodeView.reloc_comp]
    exact q.node (p.below hi) (p.node hi hcell)
  level {i cell u v lv} hi hcell hu hv hlv := by
    rw [LevelView.reloc_comp]
    have hu' : ρ.level u ∈ NodeView.levels (NodeView.reloc ρ cell) := by
      rw [NodeView.levels_reloc]; exact List.mem_map_of_mem hu
    have hv' := LevelsPlaced.below (fun v lv hv hlv => p.level hi hcell hu hv hlv) hv
    exact q.level (p.below hi) (p.node hi hcell) hu' hv' (p.level hi hcell hu hv hlv)

theorem _root_.Leap.ModuleTheory.LevelsPlaced.trans {a b c : Cells Nat} {ρ σ : Reloc} {root : Nat}
    (p : LevelsPlaced a b ρ root) (q : LevelsPlaced b c σ (ρ.level root)) :
    LevelsPlaced a c (σ.comp ρ) root := by
  intro v lv hv hlv
  rw [LevelView.reloc_comp]
  exact q _ _ (LevelsPlaced.below p hv) (p v lv hv hlv)

theorem _root_.Leap.ModuleTheory.RuleView.reloc_comp (σ ρ : Reloc) (rule : RuleView Nat) :
    RuleView.reloc (σ.comp ρ) rule = RuleView.reloc σ (RuleView.reloc ρ rule) := rfl

theorem _root_.Leap.ModuleTheory.KindView.reloc_comp (σ ρ : Reloc) (k : KindView Nat) :
    KindView.reloc (σ.comp ρ) k = KindView.reloc σ (KindView.reloc ρ k) := by
  cases k <;> simp [KindView.reloc, Reloc.comp, List.map_map, RuleView.reloc] <;> rfl

theorem _root_.Leap.ModuleTheory.IdentityView.reloc_comp (σ ρ : Reloc) (i : IdentityView Nat) :
    IdentityView.reloc (σ.comp ρ) i = IdentityView.reloc σ (IdentityView.reloc ρ i) := by
  cases i <;> simp [IdentityView.reloc, Reloc.comp, List.map_map]

/-- The term roots of a placed row are the placed term roots of its source. -/
theorem _root_.Leap.ModuleTheory.RowPlaced.termRoots {a b : Cells Nat} {ρ : Reloc} {s t : RowView Nat}
    (p : RowPlaced a b ρ s t) : RowView.termRoots t = (RowView.termRoots s).map ρ.node := by
  unfold RowView.termRoots
  rw [p.ty, p.kind, p.identity]
  rcases s with ⟨_, kind, _, _, identity⟩
  cases kind <;> rcases identity with _ | ⟨_ | _ | _ | _⟩ <;>
    simp [KindView.reloc, IdentityView.reloc, RuleView.reloc, List.map_map, Function.comp_def]

/-- The level roots of a placed row are the placed level roots of its source. -/
theorem _root_.Leap.ModuleTheory.RowPlaced.levelRoots {a b : Cells Nat} {ρ : Reloc} {s t : RowView Nat}
    (p : RowPlaced a b ρ s t) : RowView.levelRoots t = (RowView.levelRoots s).map ρ.level := by
  unfold RowView.levelRoots
  rw [p.kind]
  cases s.kind <;> simp [KindView.reloc]

theorem _root_.Leap.ModuleTheory.RowPlaced.trans {a b c : Cells Nat} {ρ σ : Reloc} {s t u : RowView Nat}
    (p : RowPlaced a b ρ s t) (q : RowPlaced b c σ t u) : RowPlaced a c (σ.comp ρ) s u where
  name := by rw [q.name, p.name]; rfl
  params := by rw [q.params, p.params, List.map_map]; rfl
  ty := by rw [q.ty, p.ty]; rfl
  kind := by rw [q.kind, p.kind, KindView.reloc_comp]
  unsafeFlag := q.unsafeFlag.trans p.unsafeFlag
  partialFlag := q.partialFlag.trans p.partialFlag
  identity := by
    rw [q.identity, p.identity, Option.map_map]
    congr 1; funext i; exact (IdentityView.reloc_comp σ ρ i).symm
  trees root h := (p.trees root h).trans (q.trees _ (by rw [p.termRoots]; exact List.mem_map_of_mem h))
  levels root h := LevelsPlaced.trans (p.levels root h)
    (q.levels _ (by rw [p.levelRoots]; exact List.mem_map_of_mem h))

end Leap.ImageTheory
