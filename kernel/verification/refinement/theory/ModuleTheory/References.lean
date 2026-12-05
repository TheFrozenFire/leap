module

public import ModuleTheory.Coupling
public import ModuleTheory.ReadingTransport

/-! # Operand resolution under placement of a captured field -/

@[expose] public section

namespace Leap.ModuleTheory

open Leap.EndStatement Leap.SessionTheory

/-- The declarations and spellings tested at a site follow the placement of
its captured bindings. -/
structure RefsPlacedAt (φ : Placement → Placement) (ρ : Reloc) (source target : Capture Nat)
    (operands : Nat → Prop) (spellings : Lean.Name → Prop) : Prop where
  resolve : ∀ {n o}, operands n → resolveAt source n = some o → resolveAt target (ρ.decl n) = some (φ o)
  support : ∀ {s o}, spellings s → supportAt source s = some o → supportAt target s = some (φ o)

def TreeDeclOperand (a : Cells Nat) (root n : Nat) : Prop :=
  ∃ i cell, Below a.node NodeView.children root i ∧ a.node i = some cell ∧ n ∈ NodeView.declarations cell

def TreeSpelling (a : Cells Nat) (root : Nat) (s : Lean.Name) : Prop :=
  ∃ i cell, Below a.node NodeView.children root i ∧ a.node i = some cell ∧ s ∈ NodeView.spellings cell

abbrev TreeRefsPlaced (φ : Placement → Placement) (ρ : Reloc) (source target : Capture Nat) (root : Nat) :=
  RefsPlacedAt φ ρ source target (TreeDeclOperand source.cells root) (TreeSpelling source.cells root)

/-- The captured resolver is itself the head reading for installed operands. -/
def OccurrenceHead (c : Capture Nat) (n : Nat) (o : Placement) : Prop := resolveAt c n = some o

theorem occurrenceHead_unique (c : Capture Nat) {n : Nat} {s t : Placement}
    (left : OccurrenceHead c n s) (right : OccurrenceHead c n t) : s = t :=
  Option.some.inj (left.symm.trans right)

theorem TreeRefsPlaced.const {φ : Placement → Placement} {ρ : Reloc} {source target : Capture Nat} {root : Nat}
    (h : TreeRefsPlaced φ ρ source target root) {i n : Nat} {us : List Nat} {o : Placement}
    (below : Below source.cells.node NodeView.children root i)
    (cell : source.cells.node i = some (.const n us)) (read : OccurrenceHead source n o) :
    OccurrenceHead target (ρ.decl n) (φ o) :=
  h.resolve ⟨i, _, below, cell, by simp [NodeView.declarations]⟩ read

theorem TreeRefsPlaced.proj {φ : Placement → Placement} {ρ : Reloc} {source target : Capture Nat} {root : Nat}
    (h : TreeRefsPlaced φ ρ source target root) {i n field subject : Nat} {o : Placement}
    (below : Below source.cells.node NodeView.children root i)
    (cell : source.cells.node i = some (.proj n field subject)) (read : OccurrenceHead source n o) :
    OccurrenceHead target (ρ.decl n) (φ o) :=
  h.resolve ⟨i, _, below, cell, by simp [NodeView.declarations]⟩ read

/-- The public tables preserve each demanded binding and the meaning of its
coordinate along a world morphism. -/
theorem TreeRefsPlaced.pub {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    {ρ : Reloc} {source target : Capture Nat} {root : Nat} (h : TreeRefsPlaced φ ρ source target root) :
    TreeBindingsPlaced source.cells ρ root (TWorld.pubAt Ws source) (TWorld.pubAt Wt target) m.ρ where
  seed := m.seed
  decor := fun η d hd => by
    change Wt.indDecor (m.ρ.apply η) = _
    rw [m.decor η, show Ws.indDecor η = some d from hd]
    rfl
  decl := fun below cell n hn o rc read role => ⟨φ o, h.resolve ⟨_, _, below, cell, hn⟩ read, m.coord _ _ role⟩
  support := fun below cell s hs o rc read role =>
    ⟨φ o, h.support ⟨_, _, below, cell, hs⟩ read, m.coord _ _ role⟩

/-- The checker keeps the same correspondence after filtering out missing coordinates. -/
theorem TreeRefsPlaced.chk {Ws Wt : TWorld} {φ : Placement → Placement} (m : WMor Ws Wt φ)
    {ρ : Reloc} {source target : Capture Nat} {root : Nat} (h : TreeRefsPlaced φ ρ source target root) :
    TreeBindingsPlaced source.cells ρ root (TWorld.chkAt Ws source) (TWorld.chkAt Wt target) m.ρ where
  seed := m.seed
  decor := fun η d hd => by
    change Wt.indDecor (m.ρ.apply η) = _
    rw [m.decor η, show Ws.indDecor η = some d from hd]
    rfl
  decl := by
    intro i cell below atCell n hn o rc read role
    have readPublic := (onCoordinates_eq_some.mp read).1
    have targetRole := m.coord _ _ role
    exact ⟨φ o, onCoordinates_eq_some.mpr ⟨h.resolve ⟨i, cell, below, atCell, hn⟩ readPublic,
      by simp [targetRole]⟩, targetRole⟩
  support := by
    intro i cell below atCell s hs o rc read role
    have readPublic := (onCoordinates_eq_some.mp read).1
    have targetRole := m.coord _ _ role
    exact ⟨φ o, onCoordinates_eq_some.mpr ⟨h.support ⟨i, cell, below, atCell, hs⟩ readPublic,
      by simp [targetRole]⟩, targetRole⟩

end Leap.ModuleTheory
