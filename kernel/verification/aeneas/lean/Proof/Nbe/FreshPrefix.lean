import Proof.Nbe.Fresh
import Proof.Nbe.MemoPrefixSlots
import Proof.Nbe.PrefixSupportBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe

/-- Allocating an immutable value appends no replayable memos. -/
theorem MemoPrefixes.push {W names self self' val v}
    (memos : MemoPrefixes W (Rd.ofEngine names self))
    (call : nbe.Engine.push self val = ok (v, self')) :
    MemoPrefixes W (Rd.ofEngine names self') := by
  obtain ⟨_, vals, appended, rfl⟩ := push_structure call
  apply memos.appendVals vals
  · intro i slot stored
    rw [appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).1]
    exact stored
  · intro i slot stored missing
    change vals.val[i]? = some slot at stored
    rw [appended, List.getElem?_append_right (List.getElem?_eq_none_iff.mp missing)] at stored
    have index : i - self.s.vals.val.length = 0 := by
      by_contra different
      simp [different] at stored
    simp only [index, List.getElem?_cons_zero, Option.some.injEq] at stored
    subst slot
    exact ⟨rfl, rfl, rfl⟩

/-- Fresh rigid variables preserve memo certificates on table hits and allocations. -/
theorem MemoPrefixes.fresh {W names self self' level ty v}
    (memos : MemoPrefixes W (Rd.ofEngine names self))
    (call : nbe.Engine.fresh self level ty = ok (v, self')) :
    MemoPrefixes W (Rd.ofEngine names self') := by
  unfold nbe.Engine.fresh at call
  obtain ⟨key, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨probe, vars⟩, _, call⟩ := bind_eq_ok call
  have before := memos.transfer (StoreExtends.varsTable (Rd.ofEngine names self) vars)
    (.of_eq rfl rfl rfl rfl)
  cases probe with
  | Found v =>
    cases Result.ok_injective call
    exact before
  | Vacant slot =>
    obtain ⟨⟨w, en⟩, pushed, call⟩ := bind_eq_ok call
    obtain ⟨vars', _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact (before.push pushed).transfer (StoreExtends.varsTable (Rd.ofEngine names en) vars')
      (.of_eq rfl rfl rfl rfl)

/-- Fresh rigid variables change no term-local identifiers. -/
theorem fresh_local_ids {self self' level ty v}
    (call : nbe.Engine.fresh self level ty = ok (v, self')) :
    self'.s.local_ids = self.s.local_ids := by
  unfold nbe.Engine.fresh at call
  obtain ⟨key, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨probe, vars⟩, _, call⟩ := bind_eq_ok call
  cases probe with
  | Found v => cases Result.ok_injective call; rfl
  | Vacant slot =>
    obtain ⟨⟨w, en⟩, pushed, call⟩ := bind_eq_ok call
    obtain ⟨vars', _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    obtain ⟨_, _, _, rfl⟩ := push_structure pushed
    rfl

/-- Fresh allocation retains local-prefix evidence and returns a variable bounded by its type. -/
theorem fresh_prefix {W names self self' level ty v G Δ D n}
    (call : nbe.Engine.fresh self level ty = ok (v, self'))
    (inv : Inv W G Δ names self) (read : ReadsVal (Rd.ofEngine names self) ty D)
    (active : G.UsableVal Δ ty)
    (memos : MemoPrefixes W (Rd.ofEngine names self))
    (prefixes : StorePrefixInv W (Rd.ofEngine names self)) (bounded : D.LocalPrefix W n) :
    LocalFootprint n self self' ∧ StorePrefixInv W (Rd.ofEngine names self') ∧
      MemoPrefixes W (Rd.ofEngine names self') ∧ PrefixValReads W n (Rd.ofEngine names self') v := by
  obtain ⟨G', Δ', _, _, _, growth, result⟩ :=
    fresh_spec W names self level ty v self' call G Δ D inv read active
  have locals : self'.s.locals = self.s.locals ∧ self'.s.eval = self.s.eval := by
    unfold nbe.Engine.fresh at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨probe, _⟩, _, call⟩ := bind_eq_ok call
    cases probe with
    | Found v => cases Result.ok_injective call; exact ⟨rfl, rfl⟩
    | Vacant slot =>
      obtain ⟨⟨_, _⟩, pushed, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      obtain ⟨_, _, _, rfl⟩ := push_structure pushed
      exact ⟨rfl, rfl⟩
  exact ⟨.of_eq (congrArg (·.contents) (fresh_local_ids call)),
    prefixes.transfer growth locals.1 locals.2, memos.fresh call,
    _, (result v rfl).1, bounded, trivial⟩

end Kernel.Proof.Nbe
