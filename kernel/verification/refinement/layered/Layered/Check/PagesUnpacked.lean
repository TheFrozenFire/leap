import Layered.Check.InputShape
import Layered.Check.EnvTransaction

/-!
# Page trimming on unpacked inputs

Visiting a page cache through an exclusive `Arc` borrow, and `trim_decoded_pages` as the identity on an input none of whose tables is packed.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models

namespace Layered.Check

theorem arc_pages_mut_agree {C Record : Type}
    (inst : storage.PageCache C Record) (hArc : ArcGetMutLaw)
    {x : alloc.sync.Arc C} {o : Option (storage.page_cache.Pages Record)}
    {back : Option (storage.page_cache.Pages Record) → alloc.sync.Arc C}
    (h : alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut inst x = Result.ok (o, back)) :
    (o = none ∧ back none = x) ∨
    (∃ back0 : Option (storage.page_cache.Pages Record) → C,
      inst.pages_mut x = Result.ok (o, back0) ∧ ∀ o', back o' = back0 o') := by
  unfold alloc.sync.Arc.Insts.Leap_kernelStoragePageCache.pages_mut at h
  obtain ⟨⟨o0, gm⟩, hgm, h⟩ := bind_eq_ok h
  rcases hArc x o0 gm hgm with ⟨rfl, hback⟩ | ⟨rfl, hback⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inl ⟨rfl, hback⟩
  · simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨o1, b1⟩, hpm, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .inr ⟨b1, hpm, fun o' => hback (b1 o')⟩

theorem visit_of_pages_mut_agree {C Record : Type}
    (inst : storage.PageCache C Record)
    {Rel : C → C → Prop} (hRefl : ∀ x, Rel x x)
    {b b' : parse.pages.Budget} {x x' : C}
    (hMut : ∀ o back, inst.pages_mut x = Result.ok (o, back) →
      (o = none → back none = x) ∧
      (∀ p, o = some p → back (some p) = x ∧
        ∀ p' budget, storage.page_cache.Pages.trim p budget = Result.ok p' →
          Rel x (back (some p'))))
    (h : parse.pages.Budget.visit inst b x = Result.ok (b', x')) :
    Rel x x' := by
  unfold parse.pages.Budget.visit at h
  obtain ⟨⟨o, pb⟩, hpm, h⟩ := bind_eq_ok h
  obtain ⟨hNone, hSome⟩ := hMut o pb hpm
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hsRel : (∀ c1, s = Sum.inl c1 → Rel x c1) ∧ (∀ b1 c1, s = Sum.inr (b1, c1) → Rel x c1) := by
    cases o with
    | none =>
      cases Result.ok_injective hs
      exact ⟨(fun _ he => by cases Sum.inl.inj he; rw [hNone rfl]; exact hRefl x),
        fun _ _ he => by cases he⟩
    | some p =>
      obtain ⟨hId, hTr⟩ := hSome p rfl
      obtain ⟨bsh, _, hs⟩ := bind_eq_ok hs
      cases bsh with
      | true =>
        cases Result.ok_injective hs
        exact ⟨(fun _ he => by cases Sum.inl.inj he; rw [hId]; exact hRefl x),
          fun _ _ he => by cases he⟩
      | false =>
        obtain ⟨bytes, _, hs⟩ := bind_eq_ok hs
        cases hk : b.keep with
        | none =>
          rw [hk] at hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          exact ⟨(fun _ he => by cases he), fun _ _ he => by
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inr.inj he); rw [hId]; exact hRefl x⟩
        | some keep =>
          rw [hk] at hs
          iterate 6 obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨p', htr, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          exact ⟨(fun _ he => by cases he), fun _ _ he => by
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Sum.inr.inj he); exact hTr p' _ htr⟩
  cases s with
  | inr p =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact hsRel.2 p.1 p.2 rfl
  | inl c1 =>
    have hc1 := hsRel.1 c1 rfl
    dsimp only at h
    by_cases hkb : core.option.Option.is_none b.keep = true
    · simp only [hkb] at h
      obtain ⟨o1, _, h⟩ := bind_eq_ok h
      cases o1 with
      | none =>
        have h2 := (Prod.mk.inj (Result.ok_injective h)).2
        exact h2 ▸ hc1
      | some _ =>
        iterate 2 obtain ⟨_, _, h⟩ := bind_eq_ok h
        have h2 := (Prod.mk.inj (Result.ok_injective h)).2
        exact h2 ▸ hc1
    · simp only [hkb] at h
      have h2 := (Prod.mk.inj (Result.ok_injective h)).2
      exact h2 ▸ hc1

/-- `parse.pages.trim_decoded_pages` is the literal identity on any unpacked (`flat = none`) input
using ONLY `ArcGetMutLaw` (zero `PagesTrimLaw` needed). -/
theorem trim_decoded_pages_unpacked (hArc : ArcGetMutLaw)
    {inp inp' : parse.Input} (hu : InputUnpacked inp)
    (h : parse.pages.trim_decoded_pages inp = Result.ok inp') :
    inp' = inp := by
  sorry

end Layered.Check
