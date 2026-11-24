module
public meta import Lean.Elab.ElabRules
public meta import Lean.Elab.Tactic.BuiltinTactic
public section

open Lean Elab Lean.Order

instance probePartialOrderProp : PartialOrder Prop where
  rel p q := p → q
  rel_refl := id
  rel_trans := fun h1 h2 x => h2 (h1 x)
  rel_antisymm := fun h1 h2 => propext ⟨h1, h2⟩

theorem probeLePiEqForall {σ : Type u} {β : σ → Type v} [∀ s, PartialOrder (β s)]
    (a b : ∀ s, β s) : (a ⊑ b) = ∀ s, a s ⊑ b s := rfl

theorem probeLeOfForallLe {σ : Type u} {β : Type v} [PartialOrder β] {f g : σ → β} :
    (∀ s, f s ⊑ g s) → f ⊑ g := fun h s => h s

elab "probe_goal" : tactic => do
  let g ← Tactic.getMainGoal
  let ty ← g.getType
  let mctx ← getMCtx
  let mvs := (ty.collectMVars {}).result
  let mut out := m!"type: {repr ty}\ninstantiated: {← instantiateMVars ty}\n"
  for m in mvs do
    out := out ++ m!"{repr m.name} assigned-in-value {(mctx.getExprAssignmentCore? m).isSome} isAssigned {← m.isAssigned} decl {(mctx.findDecl? m).isSome}\n"
  throwError out

example (f g : Nat → Nat → Prop) (h : ∀ a b, f a b ⊑ g a b) : f ⊑ g := by
  sym =>
    apply probeLeOfForallLe
    intro a
    simp [probeLePiEqForall]
    tactic => exact h a
