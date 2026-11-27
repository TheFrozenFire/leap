module
public meta import Lean.Elab.Tactic.BuiltinTactic
public meta import Lean.Elab.Tactic.Simp
public section

inductive AsyncVector (α : Type u) : Nat → Type u where
  | nil : AsyncVector α 0
  | cons (head : α) (tail : AsyncVector α n) : AsyncVector α (n + 1)

namespace AsyncVector

def nth : ∀ {n}, AsyncVector α n → Fin n → α
  | n + 1, cons x xs, ⟨0, _⟩ => x
  | n + 1, cons x xs, ⟨k + 1, _⟩ => xs.nth ⟨k, sorry⟩

def snoc : ∀ {n : Nat} (xs : AsyncVector α n) (x : α), AsyncVector α (n + 1)
  | _, nil, x' => cons x' nil
  | _, cons x xs, x' => cons x (snoc xs x')

theorem nth_snoc_eq (k : Fin (n + 1)) (v : AsyncVector α n)
    (h : k.val = n) : (v.snoc x).nth k = x := by
  cases k; rename_i k hk
  induction v generalizing k <;> subst h
  · simp only [nth, snoc]
  · simp! [*, nth]

/--
warning: declaration uses `sorry`
---
warning: declaration uses `sorry`
---
warning: declaration uses `sorry`
-/
#guard_msgs in
theorem nth_snoc_eq_again (k : Fin (n + 1)) (v : AsyncVector α n)
    (h : k.val = n) : (v.snoc x).nth k = x := by
  cases k; rename_i k hk
  induction v generalizing k <;> subst h
  · simp only [nth, snoc]
  · simp [*, nth, snoc]

end AsyncVector
