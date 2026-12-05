module

public import ModuleTheory.Placement
public import SessionTheory.Reading

/-!
# Readings depend only on the cells they reach

A universe reading at a level slot reads only the level cells below it, and a term reading at a
node below a root reads only the node cells below that root and the level cells below their level
operands. Two cell tables that agree there give the same readings. Relocations compose, and so do
tree and level placements.
-/

@[expose] public section

namespace Leap.ModuleTheory

open Leap.SessionTheory Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ a b, a ∈ l₁ → R a b → S a b) →
      List.Forall₂ S l₁ l₂
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, f => .cons (f _ _ (List.mem_cons_self ..) h)
      (forall₂_imp_mem t fun a b ha hr => f a b (List.mem_cons_of_mem _ ha) hr)

/-- A universe reading below a level slot moves to level cells that agree below that slot. -/
theorem RawUnivDenotes.congr {lv₁ lv₂ : Nat → Option (LevelView Nat)} {ps : List Nat}
    {hn : ps.Nodup} {u : Nat}
    (agree : ∀ v, Below lv₁ LevelView.children u v → lv₂ v = lv₁ v) :
    ∀ {l : Nat} {r : RawLevel ps.length}, RawUnivDenotes id lv₁ ps hn l r →
      Below lv₁ LevelView.children u l → RawUnivDenotes id lv₂ ps hn l r := by
  intro l r h
  induction h with
  | zero hl => intro hb; exact .zero (by rw [id, agree _ hb]; exact hl)
  | param hl hp => intro hb; exact .param (by rw [id, agree _ hb]; exact hl) hp
  | succ hl _ ih =>
    intro hb
    exact .succ (by rw [id, agree _ hb]; exact hl) (ih (.child hb hl (by simp [LevelView.children])))
  | max hl _ _ iha ihb =>
    intro hb
    exact .max (by rw [id, agree _ hb]; exact hl) (iha (.child hb hl (by simp [LevelView.children])))
      (ihb (.child hb hl (by simp [LevelView.children])))
  | imax hl _ _ iha ihb =>
    intro hb
    exact .imax (by rw [id, agree _ hb]; exact hl) (iha (.child hb hl (by simp [LevelView.children])))
      (ihb (.child hb hl (by simp [LevelView.children])))

theorem UnivDenotes.congr {lv₁ lv₂ : Nat → Option (LevelView Nat)} {ps : List Nat} {hn : ps.Nodup}
    {l : Nat} {u : Level ps.length}
    (agree : ∀ v, Below lv₁ LevelView.children l v → lv₂ v = lv₁ v)
    (h : UnivDenotes id lv₁ ps hn l u) : UnivDenotes id lv₂ ps hn l u := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, RawUnivDenotes.congr agree hr .root, rfl⟩

/-- A term reading below a root moves to cells that agree with it below the root: on the node
cells below the root, and on the level cells below the level operands of those nodes. -/
theorem ExprDenotes.congr {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable Nat E pre} {nodes₁ nodes₂ : Nat → Option (NodeView Nat)}
    {lv₁ lv₂ : Nat → Option (LevelView Nat)} {ps : List Nat} {hn : ps.Nodup} {root : Nat}
    (agreeN : ∀ i, Below nodes₁ NodeView.children root i → nodes₂ i = nodes₁ i)
    (agreeL : ∀ i cell, Below nodes₁ NodeView.children root i → nodes₁ i = some cell →
      ∀ u ∈ NodeView.levels cell, ∀ v, Below lv₁ LevelView.children u v → lv₂ v = lv₁ v) :
    ∀ {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : Nat → Option (Var n)} {e : Nat}
      {t : Expr ζ ps.length n},
      ExprDenotes id E K B nodes₁ lv₁ ps hn Ξ φ e t → Below nodes₁ NodeView.children root e →
      ExprDenotes id E K B nodes₂ lv₂ ps hn Ξ φ e t := by
  intro n m Ξ φ e t h
  induction h with
  | bound hlt hc => intro hb; exact .bound hlt (by rw [id, agreeN _ hb]; exact hc)
  | free hc hv => intro hb; exact .free (by rw [id, agreeN _ hb]; exact hc) hv
  | sort hc hu =>
    intro hb
    exact .sort (by rw [id, agreeN _ hb]; exact hc)
      (UnivDenotes.congr (agreeL _ _ hb hc _ (by simp [NodeView.levels])) hu)
  | const hc hres hco hus hden =>
    intro hb
    refine .const (by rw [id, agreeN _ hb]; exact hc) hres hco ?_ hden
    exact forall₂_imp_mem hus fun u _ hu hd =>
      UnivDenotes.congr (agreeL _ _ hb hc u (by simpa [NodeView.levels] using hu)) hd
  | app hc _ _ ihf iha =>
    intro hb
    exact .app (by rw [id, agreeN _ hb]; exact hc) (ihf (.child hb hc (by simp [NodeView.children])))
      (iha (.child hb hc (by simp [NodeView.children])))
  | lam hc _ _ iht ihb =>
    intro hb
    exact .lam (by rw [id, agreeN _ hb]; exact hc) (iht (.child hb hc (by simp [NodeView.children])))
      (ihb (.child hb hc (by simp [NodeView.children])))
  | pi hc _ _ iht ihb =>
    intro hb
    exact .pi (by rw [id, agreeN _ hb]; exact hc) (iht (.child hb hc (by simp [NodeView.children])))
      (ihb (.child hb hc (by simp [NodeView.children])))
  | letE hc _ _ _ iht ihv ihb =>
    intro hb
    exact .letE (by rw [id, agreeN _ hb]; exact hc) (iht (.child hb hc (by simp [NodeView.children])))
      (ihv (.child hb hc (by simp [NodeView.children]))) (ihb (.child hb hc (by simp [NodeView.children])))
  | natLit hc hl => intro hb; exact .natLit (by rw [id, agreeN _ hb]; exact hc) hl
  | strLit hc hl => intro hb; exact .strLit (by rw [id, agreeN _ hb]; exact hc) hl
  | proj hc hres hco hd hu hlt hf _ hty hown htel ihs =>
    intro hb
    exact .proj (by rw [id, agreeN _ hb]; exact hc) hres hco hd hu hlt hf
      (ihs (.child hb hc (by simp [NodeView.children]))) hty hown htel

/-- `σ` after `ρ`. -/
def Reloc.comp (σ ρ : Reloc) : Reloc :=
  ⟨σ.decl ∘ ρ.decl, σ.name ∘ ρ.name, σ.node ∘ ρ.node, σ.level ∘ ρ.level⟩

theorem LevelView.reloc_comp (σ ρ : Reloc) (lv : LevelView Nat) :
    LevelView.reloc (σ.comp ρ) lv = LevelView.reloc σ (LevelView.reloc ρ lv) := by
  cases lv <;> rfl

theorem NodeView.reloc_comp (σ ρ : Reloc) (cell : NodeView Nat) :
    NodeView.reloc (σ.comp ρ) cell = NodeView.reloc σ (NodeView.reloc ρ cell) := by
  cases cell <;> simp [NodeView.reloc, Reloc.comp, List.map_map]

theorem NodeView.children_reloc (ρ : Reloc) (cell : NodeView Nat) :
    NodeView.children (NodeView.reloc ρ cell) = (NodeView.children cell).map ρ.node := by
  cases cell <;> rfl

theorem NodeView.levels_reloc (ρ : Reloc) (cell : NodeView Nat) :
    NodeView.levels (NodeView.reloc ρ cell) = (NodeView.levels cell).map ρ.level := by
  cases cell <;> rfl

theorem LevelView.children_reloc (ρ : Reloc) (lv : LevelView Nat) :
    LevelView.children (LevelView.reloc ρ lv) = (LevelView.children lv).map ρ.level := by
  cases lv <;> rfl

/-- A level tree placed node by node is reached along the placed paths. -/
theorem LevelsPlaced.below {a b : Cells Nat} {ρ : Reloc} {u : Nat}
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
theorem TreePlaced.below {a b : Cells Nat} {ρ : Reloc} {root : Nat} (p : TreePlaced a b ρ root)
    {i : Nat} (hi : Below a.node NodeView.children root i) :
    Below b.node NodeView.children (ρ.node root) (ρ.node i) := by
  induction hi with
  | root => exact .root
  | @child i j cell hi hcell hj ih =>
    refine .child ih (p.node hi hcell) ?_
    rw [NodeView.children_reloc]
    exact List.mem_map_of_mem hj

theorem TreePlaced.trans {a b c : Cells Nat} {ρ σ : Reloc} {root : Nat}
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

theorem LevelsPlaced.trans {a b c : Cells Nat} {ρ σ : Reloc} {root : Nat}
    (p : LevelsPlaced a b ρ root) (q : LevelsPlaced b c σ (ρ.level root)) :
    LevelsPlaced a c (σ.comp ρ) root := by
  intro v lv hv hlv
  rw [LevelView.reloc_comp]
  exact q _ _ (LevelsPlaced.below p hv) (p v lv hv hlv)

/-- The term roots of a placed row are the placed term roots of its source. -/
theorem RowPlaced.termRoots {a b : Cells Nat} {ρ : Reloc} {s t : RowView Nat}
    (p : RowPlaced a b ρ s t) : RowView.termRoots t = (RowView.termRoots s).map ρ.node := by
  unfold RowView.termRoots
  rw [p.ty, p.kind, p.identity]
  rcases s with ⟨_, kind, _, _, identity⟩
  cases kind <;> rcases identity with _ | ⟨_ | _ | _ | _⟩ <;>
    simp [KindView.reloc, IdentityView.reloc, RuleView.reloc, List.map_map, Function.comp_def]

/-- The level roots of a placed row are the placed level roots of its source. -/
theorem RowPlaced.levelRoots {a b : Cells Nat} {ρ : Reloc} {s t : RowView Nat}
    (p : RowPlaced a b ρ s t) : RowView.levelRoots t = (RowView.levelRoots s).map ρ.level := by
  unfold RowView.levelRoots
  rw [p.kind]
  cases s.kind <;> simp [KindView.reloc]

/-- A path through cells that agree with `c` along `c`'s paths is a path through `c`. -/
theorem Below.transfer {α : Type} {c c' : Nat → Option α} {ch : α → List Nat} {root : Nat}
    (agree : ∀ j, Below c ch root j → c' j = c j) {i : Nat} (h : Below c' ch root i) :
    Below c ch root i := by
  induction h with
  | root => exact .root
  | @child i j cell _ hc hj ih => exact .child ih (by rw [← agree i ih]; exact hc) hj

/-- A path through `c` along which `c'` agrees with `c` is a path through `c'`. -/
theorem Below.transfer_fwd {α : Type} {c c' : Nat → Option α} {ch : α → List Nat} {root : Nat}
    (agree : ∀ j, Below c ch root j → c' j = c j) {i : Nat} (h : Below c ch root i) :
    Below c' ch root i := by
  induction h with
  | root => exact .root
  | @child i j cell hb hc hj ih => exact .child ih (by rw [agree i hb]; exact hc) hj

end Leap.ModuleTheory
