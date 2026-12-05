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

end Leap.SessionTheory
