import Layered.Check.WorldMatches
import Layered.Check.CheckEq

/-!
# Declaring a Quotient Primitive

The steps of `quotient::declare` (`quotient.rs:16-96`) around the two signature checks: the
closedness check of the declared type and `builtins::validate` on a quotient name.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `Input::check_closed` (`parse.rs`): an accepted root is a closed term of the store. -/
theorem check_closed_ok {inp : parse.Input} {n root : U32}
    (hok : StoreOK inp.t.u.levels inp.t.scope)
    (h : parse.Input.check_closed inp n root = ok (.Ok ())) : TermClosed inp.t root := by
  unfold parse.Input.check_closed at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  simp only [lift, bind_ok] at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  have hcell := arena_index_cell hok.terms.metasWF hm
  rw [cast_usize_val] at hcell
  by_cases h0 : m.free = 0#u32
  · have hlt : root.val < arenaLen inp.t.scope.nodes := by
      rw [← hok.terms.len]
      exact arenaCell_some_lt hok.terms.metasWF hcell
    obtain ⟨raw, hraw⟩ := hok.terms.decodes root hlt
    have hfree := hok.terms.free root m raw hcell hraw
    rw [h0] at hfree
    exact ⟨raw, hraw, by simpa using hfree.symm⟩
  · simp only [h0, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

/-- `builtins::validate` (`builtins.rs:68-77`) accepts a declaration with a quotient name only when
it is safe. -/
theorem validate_quotient_safe {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {d : env.Decl} {nm : alloc.sync.Arc Str}
    (hname : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ev.names
      (UScalar.cast .Usize d.name) = ok nm)
    (hq : builtins.quotient_name nm = ok true)
    (h : builtins.validate t ev ctx d = ok (.Ok (), t')) :
    d.unsafe_ = false ∧ d.«partial» = false := by
  unfold builtins.validate at h
  simp only [env.Environment.impl.names, lift, bind_ok, hname, alloc.sync.Arc.as_ref, hq] at h
  obtain ⟨shape, _, h⟩ := bind_eq_ok h
  simp only [↓reduceIte, bind_ok] at h
  cases hu : d.unsafe_
  · cases hp : d.«partial»
    · exact ⟨rfl, rfl⟩
    · simp only [hu, hp, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
  · simp only [hu, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1

end Layered.Check
