import ConLeche.SetModel.Ops

open ConLeche ConLeche.SetModel ConLeche.SetTheory

namespace Kernel.Proof.Nbe

universe u v

/-- Full inference establishes grading; infer-only inference consumes it. -/
inductive Grade where
  | full
  | io
  deriving DecidableEq, Repr

/-- A representation-sensitive semantic type view. `Code` records a binder's
domain representation, captured environment and body; it is not an evaluator.
The fibres retain their own type views, including delayed body-type structure. -/
inductive TypeShape (Code : Type u) (V : Type v) where
  | atom : V → TypeShape Code V
  | pi : Code → V → (V → TypeShape Code V) → TypeShape Code V

variable {Code : Type u} {V : Type v} [SetTheory V]

/-- The set denoted by a type view, forgetting its representation. -/
noncomputable def TypeShape.meaning : TypeShape Code V → V
  | .atom X => X
  | .pi _ A B => piV A (fun x => (B x).meaning)

/-- Grading of the type view, including its domain and every on-domain fibre. -/
def TypeShape.Graded : TypeShape Code V → Prop
  | .atom X => IsTy X
  | .pi _ A B => IsTy A ∧ ∀ x, x ∈ˢ A → (B x).Graded

theorem TypeShape.Graded.isTy {T : TypeShape Code V} (h : T.Graded) :
    IsTy T.meaning := by
  cases T with
  | atom X => exact h
  | pi code A B => exact IsTy_piV

/-- The membership clause certifies the type view's grading as well as membership. -/
def IOMem (T : TypeShape Code V) (x : V) : Prop :=
  T.Graded ∧ x ∈ˢ T.meaning

/-- Hereditary infer-only membership, retaining the Pi view rather than only
its denotation. A hereditary graph has an exact domain and an on-domain
application that is not the proof point. -/
inductive IORel : TypeShape Code V → V → Prop where
  | point {T} : IORel T pt
  | member {T x} : IOMem T x → IORel T x
  | hereditary {code A B f} :
      IsTy A →
      (∃ C : V → V, f ∈ˢ piSet A C) →
      (∃ x, x ∈ˢ A ∧ app f x ≠ pt) →
      (∀ x, x ∈ˢ A → IORel (B x) (app f x)) →
      IORel (.pi code A B) f

/-- Neutral subjects need the stronger clause used by conversion and eta. -/
def IORelN (neutral : Prop) (T : TypeShape Code V) (x : V) : Prop :=
  IORel T x ∧ (neutral → x = pt ∨ IOMem T x)

theorem IORel.atom_iff {X x : V} :
    IORel (.atom X : TypeShape Code V) x ↔ x = pt ∨ IOMem (Code := Code) (.atom X) x := by
  constructor
  · intro h
    cases h with
    | point => exact Or.inl rfl
    | member h => exact Or.inr h
  · rintro (rfl | h)
    · exact .point
    · exact .member h

theorem IORelN.of_mem {neutral : Prop} {T : TypeShape Code V} {x : V} (h : IOMem T x) :
    IORelN neutral T x := ⟨.member h, fun _ => Or.inr h⟩

theorem IORelN.point {neutral T} : IORelN (V := V) (Code := Code) neutral T pt :=
  ⟨.point, fun _ => Or.inl rfl⟩

/-- Structural agreement of type views at every on-domain argument. Binder
provenance can change between snapshots, but Pi domains and fibre views agree. -/
inductive TypeShape.Equivalent : TypeShape Code V → TypeShape Code V → Prop where
  | atom {X} : Equivalent (.atom X) (.atom X)
  | pi {code code' A B B'} :
      (∀ x, x ∈ˢ A → Equivalent (B x) (B' x)) →
      Equivalent (.pi code A B) (.pi code' A B')

theorem TypeShape.Equivalent.meaning_eq {T U : TypeShape Code V} (h : T.Equivalent U) :
    T.meaning = U.meaning := by
  induction h with
  | atom => rfl
  | pi h ih => exact piV_congr ih

theorem TypeShape.Equivalent.graded {T U : TypeShape Code V} (h : T.Equivalent U) :
    T.Graded → U.Graded := by
  induction h with
  | atom => exact id
  | pi h ih =>
    rintro ⟨hA, hB⟩
    exact ⟨hA, fun x hx => ih x hx (hB x hx)⟩

/-- Hereditary certificates transport along structural agreement of type views. -/
theorem IORel.transport {T U : TypeShape Code V} {x : V}
    (h : IORel T x) (he : T.Equivalent U) : IORel U x := by
  induction h generalizing U with
  | point => exact .point
  | member h =>
    apply IORel.member
    exact ⟨he.graded h.1, he.meaning_eq ▸ h.2⟩
  | hereditary hA hg hn hb ih =>
    cases he with
    | pi he =>
      exact .hereditary hA hg hn (fun x hx => ih x hx (he x hx))

/-- Neutral certificates retain their membership clause during transport. -/
theorem IORelN.transport {neutral : Prop} {T U : TypeShape Code V} {x : V}
    (h : IORelN neutral T x) (he : T.Equivalent U) : IORelN neutral U x := by
  refine ⟨h.1.transport he, fun hn => ?_⟩
  rcases h.2 hn with hx | hx
  · exact Or.inl hx
  · apply Or.inr
    exact ⟨he.graded hx.1, he.meaning_eq ▸ hx.2⟩

/-- Raw conversion equality yields equality for types. -/
theorem conversion_types {X Y : V} (hX : IsTy X) (hY : IsTy Y)
    (h : X ≠ pt → Y ≠ pt → X = Y) : X = Y := h hX.ne_pt hY.ne_pt

/-- Raw conversion equality yields equality for members of one common type. -/
theorem conversion_members {T X Y : V} (hT : IsTy T) (hX : X ∈ˢ T) (hY : Y ∈ˢ T)
    (h : X ≠ pt → Y ≠ pt → X = Y) : X = Y := hT.eq_of_ne_pt hX hY h

end Kernel.Proof.Nbe
