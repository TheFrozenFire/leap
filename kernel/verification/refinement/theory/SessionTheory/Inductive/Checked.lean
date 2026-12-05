module

public import SessionTheory.Inductive.Tables
public import SessionTheory.Inductive.Evidence

@[expose] public section

/-!
# The checked block

The semantic evidence of a checked block over a predecessor world: the former, entry and constructor
evidence of §12 with their dimensions tied to the block syntax, and the elimination decision.
-/

namespace Leap.SessionTheory

open Metalean Leap.EndStatement

set_option autoImplicit false

variable {H : Type} [DecidableEq H] {index : H → Nat} {h : Cut H} {q : RecordView H} {np : Nat}
  {types : List (SubmittedFormer H)}

/-- Field `g` of constructor `c` of member `j` is a return index: its local occurs in the opened index
suffix of the return spine. -/
def BlockSyntax.Fixed (syn : BlockSyntax index h q np types) (j : Fin (memberCount types syn.registry))
    (c : Fin (ctorsOf syn.outss j.val)) (g : Fin (syn.fields j c).length) : Prop :=
  BlockRaw.free ((syn.fields j c)[g]).1 ∈ (spine (syn.ret j c)).2.drop np

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ : Nat}

/-- The elimination evidence: unless the block eliminates only into `Prop`, a mutual block lives above
`Prop`, and a single member does, or has no constructors, or has one constructor each of whose fields
is a return index or lives in `Prop`. -/
def BlockSyntax.EliminationEv (syn : BlockSyntax index h q np types)
    (fe : FormerEv E₀ ℓ₀ (types.length + syn.registry.length))
    (ctor : (j : Fin (memberCount types syn.registry)) → Fin (ctorsOf syn.outss j.val) → CtorEv fe j)
    (dims : ∀ j c, (ctor j c).nf = (syn.fields j c).length) : Prop :=
  syn.onlyProp = false →
    (1 < memberCount types syn.registry → Level.one ≤ fe.level) ∧
    (memberCount types syn.registry = 1 → Level.one ≤ fe.level ∨
      (∀ j : Fin (memberCount types syn.registry), ctorsOf syn.outss j.val = 0) ∨
      ∃ (j : Fin (memberCount types syn.registry)) (c : Fin (ctorsOf syn.outss j.val)),
        ctorsOf syn.outss j.val = 1 ∧
        ∀ g : Fin (syn.fields j c).length,
          syn.Fixed j c g ∨ (ctor j c).u ⟨g.val, by rw [dims]; exact g.isLt⟩ = .zero)


/-- The named placement of each primary former, decoded at the submission cells. -/
noncomputable def primaryPlacements (syn : BlockSyntax index h q np types) : Fin types.length → NamedPlacement :=
  fun s => ⟨syn.primaryNames[s.val]'(by
      have := syn.primaryNames_dec.length_eq; simp only [List.length_map] at this; omega),
    ⟨q.epoch, q.eventIdx, s.val⟩, true⟩

/-- The named placement of every expanded member: primaries at their rows, private families past every
row of the record. -/
noncomputable def memberPlacements (syn : BlockSyntax index h q np types) :
    Fin (types.length + syn.registry.length) → NamedPlacement :=
  fun j => if hs : j.val < types.length then primaryPlacements syn ⟨j.val, hs⟩ else
    ⟨syn.priv (j.val - types.length), ⟨q.epoch, q.eventIdx, q.rows.length + (j.val - types.length)⟩, true⟩

/-- The readings of the formers in the predecessor and of the constructor roots in the public and
expanded family-axiom worlds, at the ordered universe parameters of the block. -/
def RootReadings (syn : BlockSyntax index h q np types) (W : TWorld)
    (fe : FormerEv W.E syn.universes.length (types.length + syn.registry.length))
    (ctor : (j : Fin (memberCount types syn.registry)) → Fin (ctorsOf syn.outss j.val) → CtorEv fe j)
    (pubCtor : (s : Fin types.length) → Fin ((types[s]).constructors.length) → PubCtorEv fe s) : Prop :=
  (∀ j, ExprDenotes index W.E .all (W.pub index h q.after) q.after.node q.after.level syn.universes
      syn.universes_nodup .nil (fun _ => none) (syn.former j).1 (fe.A j)) ∧
  UnivDenotes index q.after.level syn.universes syn.universes_nodup syn.resultLevel fe.level ∧
  (let A := fun s : Fin types.length => fe.A (Fin.castAdd syn.registry.length s)
   let V := axWorld W A (primaryPlacements syn) types.length (Nat.le_refl _)
   ∀ s c, ∃ X, ExprDenotes index V.1.E .all (axiomTable index W h q.before A (primaryPlacements syn))
      q.before.node q.before.level syn.universes syn.universes_nodup .nil (fun _ => none)
      (syn.pubRoot s c).1 X ∧ HEq X (pubCtor s c).ty) ∧
  (let V := axWorld W fe.A (memberPlacements syn) (types.length + syn.registry.length) (Nat.le_refl _)
   ∀ j c, ∃ X, ExprDenotes index V.1.E .all (axiomTable index W h q.after fe.A (memberPlacements syn))
      q.after.node q.after.level syn.universes syn.universes_nodup .nil (fun _ => none)
      (syn.expandedRoot j c).1 X ∧ HEq X (ctor j c).ty)

end Leap.SessionTheory
