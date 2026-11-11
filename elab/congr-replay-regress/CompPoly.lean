module
public import Mathlib.Data.Nat.Basic
@[expose] public section
namespace CongrReplay

def asyncOnly : (n : Nat) → (a : Array Nat) → (h : 0 < a.size) → Array Nat
  | 0, a, _ => a
  | n + 1, a, h => asyncOnly n a h

theorem asyncOnly_size (n : Nat) (a : Array Nat) (h : 0 < a.size) :
    (asyncOnly n a h).size = a.size := by
  induction n with
  | zero => rfl
  | succ n ih => rw [asyncOnly, ih]

def asyncThenSync : (n : Nat) → (a : Array Nat) → (h : 0 < a.size) → Array Nat
  | 0, a, _ => a
  | n + 1, a, h => asyncThenSync n a h

theorem asyncThenSync_size (n : Nat) (a : Array Nat) (h : 0 < a.size) :
    (asyncThenSync n a h).size = a.size := by
  induction n with
  | zero => rfl
  | succ n ih => rw [asyncThenSync, ih]

set_option Elab.async false in
theorem asyncThenSync_reuse (n : Nat) (a : Array Nat) (h : 0 < a.size) :
    (asyncThenSync n a h).size = a.size := by
  simp only [asyncThenSync_size]

def syncThenAsync : (n : Nat) → (a : Array Nat) → (h : 0 < a.size) → Array Nat
  | 0, a, _ => a
  | n + 1, a, h => syncThenAsync n a h

set_option Elab.async false in
theorem syncThenAsync_size (n : Nat) (a : Array Nat) (h : 0 < a.size) :
    (syncThenAsync n a h).size = a.size := by
  induction n with
  | zero => rfl
  | succ n ih => rw [syncThenAsync, ih]

theorem syncThenAsync_reuse (n : Nat) (a : Array Nat) (h : 0 < a.size) :
    (syncThenAsync n a h).size = a.size := by
  simp only [syncThenAsync_size]

end CongrReplay
