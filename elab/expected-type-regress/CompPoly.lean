module
public import Mathlib.Data.ENat.Basic
@[expose] public section
namespace LeapExpectedType
universe u

theorem direct {α : Type u} (xs : Array α) (limit i : Nat)
    (bound : limit ≤ xs.size) (h : i < limit) : Nonempty α :=
  ⟨xs[i]'(Nat.lt_of_lt_of_le h bound)⟩

theorem explicit {α : Type u} (xs : Array α) (limit i : Nat)
    (bound : limit ≤ xs.size) (h : i < limit) : Nonempty α :=
  ⟨getElem xs i (Nat.lt_of_lt_of_le h bound)⟩

theorem separated {α : Type u} (xs : Array α) (limit i : Nat)
    (bound : limit ≤ xs.size) (h : i < limit) : Nonempty α :=
  let proof : i < xs.size := Nat.lt_of_lt_of_le h bound
  ⟨xs[i]'proof⟩

class Checked (C : Type u) (E : Type u) where
  valid : C → Nat → Prop
  read (xs : C) (i : Nat) (h : valid xs i) : E

instance instCheckedArray {α : Type u} : Checked (Array α) α where
  valid xs i := i < xs.size
  read xs i h := xs[i]'h

theorem custom {α : Type u} (xs : Array α) (limit i : Nat)
    (bound : limit ≤ xs.size) (h : i < limit) : Nonempty α :=
  ⟨Checked.read xs i (Nat.lt_of_lt_of_le h bound)⟩

theorem named {α : Type u} (xs : Array α) (limit i : Nat)
    (bound : limit ≤ xs.size) (h : i < limit) : Nonempty α :=
  ⟨getElem xs i (Nat.lt_of_lt_of_le (k := xs.size) h bound)⟩

theorem index_eq {α : Type u} (xs : Array α) (limit i : Nat)
    (bound : limit ≤ xs.size) (h : i < limit) :
    getElem xs i (Nat.lt_of_lt_of_le h bound) = xs[i]'(Nat.lt_of_lt_of_le h bound) := rfl

end LeapExpectedType
end
