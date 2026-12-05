import Layered.Check.GenerateInnerCalls

/-! # The input fields carried through inductive generation -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
namespace Layered.Check

/-- An inductive stage can update terms, declarations, the store, and the context cache. -/
structure PackageProgress (a b : parse.Input) : Prop where
  fields : b = { a with
    env := b.env
    t := b.t
    checks := b.checks
    context := b.context
    context_source := b.context_source
    context_reset := b.context_reset
    generations := b.generations }
  generations : a.generations.val ≤ b.generations.val
  context : b.context = a.context ∨ a.generations.val < b.context.generation.val

private theorem fixed_fields {a b : parse.Input} (h : b = { a with t := b.t, env := b.env, checks := b.checks }) :
    PackageProgress a b := by rw [h]; exact ⟨rfl, Nat.le_refl _, .inl rfl⟩

private theorem PackageProgress.trans {a b c} (ab : PackageProgress a b) (bc : PackageProgress b c) :
    PackageProgress a c := by
  refine ⟨by rw [bc.fields, ab.fields], ab.generations.trans bc.generations, ?_⟩
  rcases bc.context with same | fresh
  · rw [same]; exact ab.context
  · exact .inr (Nat.lt_of_le_of_lt ab.generations fresh)

private theorem capture_progress {a b ctx} (h : parse.views.Input.context a = ok (ctx, b)) :
    PackageProgress a b := by
  obtain ⟨shape, same, _, count, choice⟩ := input_context_progress h
  exact ⟨by rw [shape], count, same ▸ choice⟩

private theorem PackageCapture.progress {a : parse.Input} (p : PackageCapture a) :
    PackageProgress a p.taken := by
  obtain ⟨_, _, _, take, _⟩ := package_store_fields p.selectStore
  rw [take]
  exact (capture_progress p.capture).trans (fixed_fields rfl)

private theorem declare_progress_loop :
    ∀ it inp res, inductive.declare_loop it inp = ok res → PackageProgress inp res.2 := by
  partial_induct inductive.declare_loop
  intro loop ih it inp res h
  obtain ⟨⟨o, it'⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact fixed_fields rfl
  | some d =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, ev⟩, _, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases Result.ok_injective h; exact fixed_fields rfl
    | Ok _ => exact (fixed_fields (a := inp) (b := {inp with env := ev}) rfl).trans (ih _ _ _ h)

private theorem ctor_progress_loop (np : Usize) :
    ∀ it inp res, inductive.declare_constructors_loop it inp np = ok res → PackageProgress inp res.2 := by
  partial_induct inductive.declare_constructors_loop
  intro loop ih it inp res h
  obtain ⟨⟨o, it'⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact fixed_fields rfl
  | some c =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, ev⟩, _, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases Result.ok_injective h; exact fixed_fields rfl
    | Ok _ => exact (fixed_fields (a := inp) (b := {inp with env := ev}) rfl).trans (ih _ _ _ h)

private theorem former_progress_loop (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor) (names : Slice U32) :
    ∀ it inp recursive result out,
      inductive.declare_checked_inductives_loop inds ctors names it inp recursive result = ok out →
      PackageProgress inp (match out with | .inl i => i | .inr p => p.2) := by
  partial_induct inductive.declare_checked_inductives_loop
  intro loop ih it inp recursive result out h
  obtain ⟨⟨o, it'⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact fixed_fields rfl
  | some p =>
    obtain ⟨i, idx⟩ := p
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨branch, hb, h⟩ := bind_eq_ok h
    cases branch with
    | inl pair =>
      obtain ⟨r, e⟩ := pair
      cases Result.ok_injective h
      exact fixed_fields rfl
    | inr tuple =>
      obtain ⟨nextInput, recFlag, u, z⟩ := tuple
      have step : PackageProgress inp nextInput := by
        unwind hb
        all_goals cases Result.ok_injective hb
        exact fixed_fields rfl
      exact step.trans (ih _ _ _ _ _ h)

private theorem former_progress {inp out inds ctors names recursive result levels r}
    (h : inductive.declare_checked_inductives inp inds ctors names recursive result levels = ok (r, out)) :
    PackageProgress inp out := by
  unfold inductive.declare_checked_inductives at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact fixed_fields rfl
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨res, hr, h⟩ := bind_eq_ok h
    have progress := former_progress_loop _ _ _ _ _ _ _ _ hr
    cases res with
    | inl i => cases Result.ok_injective h; exact progress
    | inr p => cases Result.ok_injective h; exact progress

private theorem installed_progress_loop :
    ∀ it inp out, inductive.install_rules_loop it inp = ok out → PackageProgress inp out := by
  partial_induct inductive.install_rules_loop
  intro loop ih it inp out h
  obtain ⟨⟨o, it'⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact fixed_fields rfl
  | some d =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨u, put, h⟩ := bind_eq_ok h
    have step : PackageProgress inp u := by
      unfold inductive.replace at put
      obtain ⟨_, _, put⟩ := bind_eq_ok put
      obtain ⟨_, _, put⟩ := bind_eq_ok put
      cases Result.ok_injective put
      exact fixed_fields rfl
    exact step.trans (ih _ _ _ h)

theorem generate_inner_progress {inp out : parse.Input} {inds ctors names ds recFlag refFlag u ls}
    (h : inductive.generate_inner inp inds ctors names = ok (.Ok (ds, recFlag, refFlag, u, ls), out)) :
    PackageProgress inp out := by
  obtain ⟨t, _, _, _, _, _, _, _, _, _, _, _, _, _, _, p1, _, end1, b2, p2, _, end2, b3, p3, _, end3, t4, e4,
    p4, _, end4, _, depInput, _, _, declared, checked, _, _, _, _, _, _, formers, _, _, ctorsEq, _, _, _, _, _, _,
    capture, _, _, _, decl, rules, install⟩ := generate_inner_calls h
  have first := (fixed_fields (a := inp) (b := {inp with t}) rfl).trans p1.progress
  have second := (first.trans (fixed_fields (a := p1.taken) (b := {p1.taken with t := end1.en.t, checks := end1.en.s}) rfl)).trans (former_progress formers)
  unfold inductive.declare_constructors at ctorsEq
  obtain ⟨_, _, ctorsEq⟩ := bind_eq_ok ctorsEq
  have third := (((second.trans p2.progress).trans (fixed_fields (a := p2.taken)
    (b := {p2.taken with t := end2.en.t, checks := end2.en.s}) rfl)).trans (ctor_progress_loop _ _ _ _ ctorsEq)).trans p3.progress
  have fourth := (third.trans (fixed_fields (a := p3.taken)
    (b := {p3.taken with t := t4, env := e4, checks := end3.en.s}) rfl)).trans p4.progress
  have captured := (fourth.trans (fixed_fields (a := p4.taken)
    (b := {p4.taken with t := end4.en.t, checks := end4.en.s}) rfl)).trans (capture_progress capture)
  unfold inductive.declare at decl
  obtain ⟨_, _, decl⟩ := bind_eq_ok decl
  have beforeRules := captured.trans (declare_progress_loop _ _ _ decl)
  have frame := check_computation_rules_frame rules
  have afterRules := beforeRules.trans (c := checked) ⟨by rw [frame.fields], frame.generations, frame.reuseOrFresh⟩
  unfold inductive.install_rules at install
  obtain ⟨_, _, install⟩ := bind_eq_ok install
  obtain ⟨_, installed, install⟩ := bind_eq_ok install
  obtain ⟨_, _, install⟩ := bind_eq_ok install
  cases Result.ok_injective install
  exact (afterRules.trans (installed_progress_loop _ _ _ installed)).trans (fixed_fields rfl)

#print axioms generate_inner_progress
end Layered.Check
