import Proof.Nbe.FullCheckClosed
import Proof.Terms.LevelEquiv

open Aeneas Aeneas.Std Kernel.Proof.Spec

namespace Kernel.Proof.Nbe

/-- The world's expression lookup is its recorded syntax arena, including absence beyond the arena. -/
def World.SyntaxStored (W : World) : Prop :=
  ∀ handle, W.node handle = (arenaData W.terms.scope.nodes)[handle.val]?

/-- A stored expression's loose indices are exactly those mentioned in the world's syntax. -/
theorem _root_.Kernel.Proof.Spec.ExprReads.mentions_iff {W environment locals handle expr}
    (nodes : W.SyntaxStored) (reading : ExprReads W.terms environment locals handle expr) :
    ∀ i, Mentions W handle i ↔ Loose expr i := by
  dsimp only [World.SyntaxStored] at nodes
  induction reading <;> intro i <;> constructor <;> intro occurrence
  all_goals cases occurrence <;> try simp_all [nodes]
  all_goals first
    | exact .bvar
    | exact .bound (by simpa only [nodes] using ‹_›)
    | exact .appF (by assumption)
    | exact .appA (by assumption)
    | exact .lamT (by assumption)
    | exact .lamB (by assumption)
    | exact .piT (by assumption)
    | exact .piB (by assumption)
    | exact .letT (by assumption)
    | exact .letV (by assumption)
    | exact .letB (by assumption)
    | exact .proj (by assumption)
    | exact Mentions.appF (by simpa only [nodes] using ‹_›) (by simpa only [*] using ‹Loose _ _›)
    | exact Mentions.appA (by simpa only [nodes] using ‹_›) (by simpa only [*] using ‹Loose _ _›)
    | exact Mentions.lamD (by simpa only [nodes] using ‹_›) (by simpa only [*] using ‹Loose _ _›)
    | exact Mentions.lamB (by simpa only [nodes] using ‹_›) (by simpa only [*] using ‹Loose _ _›)
    | exact Mentions.piD (by simpa only [nodes] using ‹_›) (by simpa only [*] using ‹Loose _ _›)
    | exact Mentions.piB (by simpa only [nodes] using ‹_›) (by simpa only [*] using ‹Loose _ _›)
    | exact Mentions.letT (by simpa only [nodes] using ‹_›) (by simpa only [*] using ‹Loose _ _›)
    | exact Mentions.letV (by simpa only [nodes] using ‹_›) (by simpa only [*] using ‹Loose _ _›)
    | exact Mentions.letB (by simpa only [nodes] using ‹_›) (by simpa only [*] using ‹Loose _ _›)
    | exact Mentions.proj (by simpa only [nodes] using ‹_›) (by simpa only [*] using ‹Loose _ _›)

/-- Loose bound-variable occurrence is measured exactly by the expression's binder bound. -/
theorem loose_bounded_iff (expr : ConLeche.Expr) (depth : Nat) :
    (∀ i, Loose expr i → i < depth) ↔ expr.bvarBound ≤ depth := by
  induction expr generalizing depth with
  | bvar index =>
    constructor
    · intro bound; have := bound index .bvar; simp only [ConLeche.Expr.bvarBound]; omega
    · intro bound i occurrence; cases occurrence; simp only [ConLeche.Expr.bvarBound] at bound; omega
  | fvar | sort | const | lit => simp [ConLeche.Expr.bvarBound]; intro i occurrence; cases occurrence
  | app f a ihf iha =>
    rw [ConLeche.Expr.bvarBound, Nat.max_le, ← ihf, ← iha]
    constructor
    · intro bound; exact ⟨fun i h => bound i (.appF h), fun i h => bound i (.appA h)⟩
    · rintro ⟨left, right⟩ i occurrence; cases occurrence with
      | appF h => exact left i h
      | appA h => exact right i h
  | lam domain body ihd ihb | forallE domain body ihd ihb =>
    simp only [ConLeche.Expr.bvarBound, Nat.max_le, Nat.sub_le_iff_le_add]
    rw [← ihd, ← ihb]
    constructor
    · intro bound
      constructor
      · intro i h; exact bound i (by first | exact Loose.lamT h | exact Loose.piT h)
      · intro i h
        cases i with
        | zero => omega
        | succ i => have := bound i (by first | exact Loose.lamB h | exact Loose.piB h); omega
    · rintro ⟨domainBound, bodyBound⟩ i occurrence
      cases occurrence <;> first | exact domainBound i (by assumption) | have := bodyBound (i + 1) (by assumption); omega
  | letE type value body iht ihv ihb =>
    simp only [ConLeche.Expr.bvarBound, Nat.max_le, Nat.sub_le_iff_le_add]
    rw [← iht, ← ihv, ← ihb]
    constructor
    · intro bound
      refine ⟨⟨fun i h => bound i (.letT h), fun i h => bound i (.letV h)⟩, ?_⟩
      intro i h
      cases i with
      | zero => omega
      | succ i => have := bound i (.letB h); omega
    · rintro ⟨⟨typeBound, valueBound⟩, bodyBound⟩ i occurrence
      cases occurrence with
      | letT h => exact typeBound i h
      | letV h => exact valueBound i h
      | letB h => have := bodyBound (i + 1) h; omega
  | proj nm index expr ih =>
    rw [ConLeche.Expr.bvarBound, ← ih]
    constructor
    · intro bound i h; exact bound i (.proj h)
    · intro bound i h; cases h with | proj h => exact bound i h

/-- Closure of readable syntax is equivalent to the mathematical reading's zero binder bound. -/
theorem _root_.Kernel.Proof.Spec.ExprReads.closed_iff {W environment locals handle expr}
    (nodes : W.SyntaxStored) (reading : ExprReads W.terms environment locals handle expr) :
    TermClosed W handle ↔ expr.bvarBound = 0 := by
  have bound := loose_bounded_iff expr 0
  constructor
  · intro closed
    have : ∀ i, Loose expr i → i < 0 := fun i h => (closed i ((reading.mentions_iff nodes i).mpr h)).elim
    have := bound.mp this
    omega
  · intro closed i mentioned
    have := (bound.mpr (by omega)) i ((reading.mentions_iff nodes i).mp mentioned)
    omega

/-- Universe evaluation preserves the binder bound of every expression. -/
theorem evalLevels_bvarBound (valuation : ConLeche.Name → Nat) (expr : ConLeche.Expr) :
    (Terms.evalLevels valuation expr).bvarBound = expr.bvarBound := by
  induction expr <;> simp_all [Terms.evalLevels, ConLeche.Expr.bvarBound]

/-- Universe instantiation preserves the binder bound of every expression. -/
theorem instantiateLevelParams_bvarBound (parameters : List ConLeche.Name)
    (levels : List ConLeche.Level) (expr : ConLeche.Expr) :
    (expr.instantiateLevelParams parameters levels).bvarBound = expr.bvarBound := by
  induction expr <;> simp_all [ConLeche.Expr.instantiateLevelParams, ConLeche.Expr.bvarBound]

/-- Equal syntax up to universe normalization has the same loose-index bound. -/
theorem _root_.Kernel.Proof.Terms.LevelEquiv.bvarBound {left right} (agreement : Terms.LevelEquiv left right) :
    left.bvarBound = right.bvarBound := by
  have := congrArg ConLeche.Expr.bvarBound (agreement (fun _ => 0))
  simpa only [evalLevels_bvarBound] using this

end Kernel.Proof.Nbe
