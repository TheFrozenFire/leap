import Proof.Nbe.MemoPrefixSlots

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Nbe

/-- Every replayable domain memo preserves all local prefixes of its closure key. -/
def DomainPrefixes (W : World) (R : Rd) : Prop :=
  ∀ (v : nbe.V) (slot : nbe.Slot), R.s.vals.val[v.val]? = some slot → slot.dom ≠ nbe.NONE →
    MemoValuePrefix W R v slot.dom

/-- A mutation preserves domain certificates when it introduces no new domain memo. -/
theorem DomainPrefixes.transfer {W R R'} (h : DomainPrefixes W R) (growth : StoreExtends R R')
    (back : ∀ (v : nbe.V) (slot : nbe.Slot), R'.s.vals.val[v.val]? = some slot → slot.dom ≠ nbe.NONE →
      ∃ old : nbe.Slot, R.s.vals.val[v.val]? = some old ∧ old.dom = slot.dom) : DomainPrefixes W R' := by
  intro v slot stored set
  obtain ⟨old, oldStored, same⟩ := back v slot stored set
  exact same ▸ (h v old oldStored (same ▸ set)).mono growth

/-- Unchanged value slots preserve every domain certificate under store growth. -/
theorem DomainPrefixes.of_eq {W R R'} (h : DomainPrefixes W R) (growth : StoreExtends R R')
    (slots : R'.s.vals = R.s.vals) : DomainPrefixes W R' := by
  apply h.transfer growth
  intro v slot stored _
  rw [slots] at stored
  exact ⟨slot, stored, rfl⟩

/-- A slot write preserves domains when its new memo is certified for every prefix. -/
theorem DomainPrefixes.setSlot {W R v} {i : Usize} {old replacement : nbe.Slot}
    (h : DomainPrefixes W R) (index : i.val = v.val)
    (stored : R.s.vals.val[i.val]? = some old) (same : replacement.val = old.val)
    (bound : replacement.dom ≠ nbe.NONE → MemoValuePrefix W R v replacement.dom) :
    DomainPrefixes W ⟨R.names, { R.s with vals := R.s.vals.set i replacement }, R.environment⟩ := by
  have growth := StoreExtends.setSlot stored same
  intro w slot hit set
  simp only [alloc.vec.Vec.set_val_eq] at hit
  by_cases atIndex : w.val = i.val
  · have valid := (List.getElem?_eq_some_iff.mp stored).1
    rw [atIndex, List.getElem?_set_self valid] at hit
    cases hit
    have eq : w = v := UScalar.eq_of_val_eq (atIndex.trans index)
    subst w
    exact (bound set).mono growth
  · rw [List.getElem?_set_ne (Ne.symm atIndex)] at hit
    exact (h w slot hit set).mono growth

/-- Appending slots with empty domain memos preserves all replay bounds. -/
theorem DomainPrefixes.appendVals {W R} (h : DomainPrefixes W R) (vals : alloc.vec.Vec nbe.Slot)
    (old : ∀ (i : Nat) (slot : nbe.Slot), R.s.vals.val[i]? = some slot → vals.val[i]? = some slot)
    (fresh : ∀ (i : Nat) (slot : nbe.Slot), vals.val[i]? = some slot → R.s.vals.val[i]? = none →
      slot.dom = nbe.NONE) : DomainPrefixes W ⟨R.names, { R.s with vals }, R.environment⟩ := by
  apply h.transfer (StoreExtends.appendVals R vals old)
  intro v slot stored set
  cases previous : R.s.vals.val[v.val]? with
  | none => exact (set (fresh v.val slot stored previous)).elim
  | some entry =>
    have same := old v.val entry previous
    rw [stored] at same
    cases same
    exact ⟨slot, rfl, rfl⟩

end Kernel.Proof.Nbe
