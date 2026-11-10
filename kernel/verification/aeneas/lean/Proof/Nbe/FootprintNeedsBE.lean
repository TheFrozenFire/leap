import Proof.Nbe.NeedsBE
import Proof.Nbe.AllocationBE

open Aeneas Aeneas.Std Result Kernel Proof.Fixpoint

namespace Kernel.Proof.Nbe.NeedsBE

/-- Natural interning allocates no term-level local. -/
def NatFootprintSpec : Prop :=
  ∀ self n v self', nbe.Engine.nat self n = ok (v, self') → LocalFootprint 0 self self'

/-- Constant naming allocates no term-level local. -/
def NamedFootprintSpec : Prop :=
  ∀ self n levels v self', nbe.Engine.named self n levels = ok (v, self') → LocalFootprint 0 self self'

/-- Neutral elimination interning allocates no term-level local. -/
def NeutralAppFootprintSpec : Prop :=
  ∀ self f elim v self', nbe.Engine.neutral_app self f elim = ok (v, self') → LocalFootprint 0 self self'

/-- Reduction preserves the reachable term-level local prefix of its input. -/
def WhnfFootprintSpec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop := ValFootprintContract W names (Proof.Core.whnf fs)

/-- Full type checking preserves the reachable term-level local prefix of its input. -/
def CheckedTypeFootprintSpec (W : World) (names : verified_arena.Arena env.NameKey)
    (fs : Proof.Core.Functions) : Prop := ValFootprintContract W names (Proof.Core.checked_type fs)

private theorem push_local_ids {self self' : nbe.Engine} {val v}
    (h : nbe.Engine.push self val = ok (v, self')) : self'.s.local_ids = self.s.local_ids := by
  obtain ⟨_, _, _, rfl⟩ := push_structure h
  rfl

/-- Numeral interning retains every term-local lookup. -/
theorem natFootprint_spec : NatFootprintSpec := by
  intro self n v self' h
  unfold nbe.Engine.nat at h
  obtain ⟨hit, _, h⟩ := bind_eq_ok h
  cases hit with
  | some cached => cases Result.ok_injective h; exact .refl _ _
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨v, en⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have he := push_local_ids hp
    intro c i ty value hi
    change Model.FiniteMap.lookup en.s.local_ids.contents _ = _
    rw [he]

private theorem list_local_ids {self self' : nbe.Engine} {levels l}
    (h : nbe.Engine.list self levels = ok (l, self')) : self'.s.local_ids = self.s.local_ids := by
  unfold nbe.Engine.list at h
  obtain ⟨hit, _, h⟩ := bind_eq_ok h
  cases hit with
  | some cached => cases Result.ok_injective h; rfl
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl

private theorem constant_local_ids {self self' : nbe.Engine} {n l v}
    (h : nbe.Engine.constant self n l = ok (v, self')) : self'.s.local_ids = self.s.local_ids := by
  unfold nbe.Engine.constant at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨hit, _, h⟩ := bind_eq_ok h
  cases hit with
  | some cached => cases Result.ok_injective h; rfl
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, en⟩, hp, h⟩ := bind_eq_ok h
    have he := push_local_ids hp
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact he
    · cases Result.ok_injective h
      exact he

/-- Constant naming retains every term-local lookup through list and head interning. -/
theorem namedFootprint_spec : NamedFootprintSpec := by
  intro self n levels v self' h
  unfold nbe.Engine.named at h
  obtain ⟨⟨l, en⟩, hl, hc⟩ := bind_eq_ok h
  have he := (constant_local_ids hc).trans (list_local_ids hl)
  intro c i ty value hi
  change Model.FiniteMap.lookup self'.s.local_ids.contents _ = _
  rw [he]

/-- Neutral application and projection interning retain every term-local lookup. -/
theorem neutralAppFootprint_spec : NeutralAppFootprintSpec := by
  intro self f elim v self' h
  unfold nbe.Engine.neutral_app at h
  obtain ⟨stage, hstage, h⟩ := bind_eq_ok h
  have hids : match stage with
      | .inl (_, s, _, _, _) => s.local_ids = self.s.local_ids
      | .inr (_, en) => en.s.local_ids = self.s.local_ids := by
    cases elim with
    | App a =>
      obtain ⟨_, _, hstage⟩ := bind_eq_ok hstage
      obtain ⟨⟨probe, _⟩, _, hstage⟩ := bind_eq_ok hstage
      cases probe <;> cases Result.ok_injective hstage <;> rfl
    | Proj n i =>
      obtain ⟨hit, _, hstage⟩ := bind_eq_ok hstage
      cases hit <;> cases Result.ok_injective hstage <;> rfl
  have he : self'.s.local_ids = self.s.local_ids := by
    cases stage with
    | inr p =>
      cases Result.ok_injective h
      exact hids
    | inl p =>
      rcases p with ⟨e, s, f, elim, slot⟩
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, en⟩, hp, h⟩ := bind_eq_ok h
      have he := (push_local_ids hp).trans hids
      cases slot with
      | none =>
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact he
      | some slot =>
        cases elim with
        | App a =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact he
        | Proj n i =>
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact he
  intro c i ty value hi
  rw [show self'.s.local_ids = self.s.local_ids from he]

end Kernel.Proof.Nbe.NeedsBE
