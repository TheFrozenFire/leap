import Proof.Terms.CopyOnWrite

open Aeneas Aeneas.Std Result Error Proof.Fixpoint

namespace Kernel.Proof.Native

/-- Returning no mutable borrow and leaving the payload unchanged satisfies
all conditions of the erased Arc model, for every payload. It supplies no
fresh-allocation identity or unique-ownership evidence after `Arc.new`. -/
theorem absent_borrow_admissible (value : T) :
    (fun (_ : Option T) => value) none = value ∧
      ((none : Option T) = none ∨
        ((none : Option T) = some value ∧
          ∀ replacement, (fun (_ : Option T) => value) (some replacement) = replacement)) :=
  ⟨rfl, Or.inl rfl⟩

/-- The copy-on-write helper takes its panic branch when cloning succeeds
but the erased Arc model refuses both mutable borrows, including the borrow
of the freshly allocated clone. The two conditions concern the model's
payloads; no fresh-allocation ownership fact is available in `Arc T = T`. -/
theorem copy_on_write_panic_of_absent_borrows {T : Type}
    (clone : core.clone.Clone T) {shared copied : T}
    (first : (Model.arcGetMut alloc.alloc.Global shared).val.1 = none)
    (cloned : clone.clone shared = ok copied)
    (second : (Model.arcGetMut alloc.alloc.Global copied).val.1 = none) :
    env.copy_on_write clone shared = fail panic := by
  have release : (Model.arcGetMut alloc.alloc.Global shared).val.2 none = shared :=
    (Model.arcGetMut alloc.alloc.Global shared).property.1
  simp only [env.copy_on_write, alloc.sync.Arc.get_mut, bind_ok]
  dsimp! (config := {zeta := true, iota := true, proj := true}) only
  rw [first]
  simp only [core.option.Option.is_none0Mut1T0, Option.isNone_none, ite_true,
    release, alloc.sync.Arc.deref, alloc.sync.Arc.new, lift, bind_ok, cloned,
    second]

/-- With a value-preserving clone, erasing Arc identity makes the two borrow
queries identical. A single admitted absent borrow therefore forces panic
even though the Rust helper allocates a fresh Arc between those queries. -/
theorem copy_on_write_panic_of_absent_identity_clone {T : Type}
    (clone : core.clone.Clone T) {shared : T}
    (absent : (Model.arcGetMut alloc.alloc.Global shared).val.1 = none)
    (cloned : clone.clone shared = ok shared) :
    env.copy_on_write clone shared = fail panic :=
  copy_on_write_panic_of_absent_borrows clone absent cloned absent

/-- If the erased model chooses no mutable borrow for every payload, the
copy-on-write helper cannot return successfully. In Rust the clone is placed
in a fresh Arc, whose unique ownership makes the second `get_mut` succeed;
the payload-only Arc representation does not retain that fact. This is a
model obstruction to unconditional initialization, not a Rust kernel bug. -/
theorem copy_on_write_no_success_of_absent_borrows {T : Type}
    (clone : core.clone.Clone T)
    (hn : ∀ value : T, (Model.arcGetMut alloc.alloc.Global value).val.1 = none)
    (shared value : T) (back : T → T) :
    env.copy_on_write clone shared ≠ ok (value, back) := by
  intro h
  have absent {shared : T} {borrowed : Option T} {release : Option T → T}
      (hget : alloc.sync.Arc.get_mut alloc.alloc.Global shared = ok (borrowed, release)) :
      borrowed = none := by
    have he := Result.ok_injective hget
    have hf := congrArg Prod.fst he
    exact hf.symm.trans (hn shared)
  unfold env.copy_on_write at h
  obtain ⟨⟨borrowed, release⟩, hb, h⟩ := bind_eq_ok h
  have he := absent hb
  subst borrowed
  have hr := (Model.arcGetMut alloc.alloc.Global shared).property.1
  have he := Result.ok_injective hb
  have hr' : release none = shared := by
    rw [he] at hr
    exact hr
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  simp only [core.option.Option.is_none0Mut1T0, Option.isNone_none, ite_true,
    hr', alloc.sync.Arc.deref, alloc.sync.Arc.new, lift, bind_ok,
    Aeneas.Std.bind_assoc] at h
  obtain ⟨next, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨borrowed, release⟩, hb, h⟩ := bind_eq_ok h
  have he := absent hb
  subst borrowed
  simp at h

end Kernel.Proof.Native
