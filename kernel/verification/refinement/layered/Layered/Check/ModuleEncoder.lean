import Layered.Check.ModuleCodec
import Layered.Check.ModuleScope

/-! # Declaration operands at the section encoder -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (vec_push_val)

namespace Layered.Check.ModuleCodec

private noncomputable abbrev encoderGet {α : Type}
    (m : std.collections.hash.map.HashMap U32 α rustc_hash.FxBuildHasher alloc.alloc.Global)
    (key : U32) : Result (Option α) :=
  std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 m key

/-- A previously assigned declaration operand keeps its reference without advancing the encoder. -/
theorem encoder_declaration_hit {e e' : parse.artifact.arena.Encoder} {key : U32}
    {ref old : parse.artifact.wire.Row}
    (seen : encoderGet e.declarations key = ok (some old))
    (h : e.declaration key = ok (.Ok ref, e')) :
    ref = old ∧ e' = e := by
  unfold parse.artifact.arena.Encoder.declaration at h
  unfold encoderGet at seen
  rw [seen, bind_ok] at h
  obtain ⟨hRef, state⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨(core.result.Result.Ok.inj hRef).symm, state.symm⟩

/-- A new section reference uses the exact declaration row of a dependency. A new sparse slot
appends that dependency, and an existing sparse slot retains the installed list. -/
theorem encoder_section_declaration_miss {e e' : parse.artifact.arena.Encoder} {key : U32}
    {ref : parse.artifact.wire.Row} (miss : encoderGet e.declarations key = ok none)
    (sectionMode : e.addresses = none)
    (h : e.declaration key = ok (.Ok ref, e')) :
    ∃ dep installed, parse.artifact.imported_declaration e.input e.module key =
      ok (some (dep, ref.index, installed)) ∧
      (encoderGet e.import_slots dep = ok (some ref.slot) ∧ e'.imported = e.imported ∨
        encoderGet e.import_slots dep = ok none ∧
        parse.artifact.wire.index32 e.imported.len = ok (.Ok ref.slot) ∧
        e'.imported.val = e.imported.val ++ [installed]) := by
  unfold parse.artifact.arena.Encoder.declaration at h
  unfold encoderGet at miss
  rw [miss, bind_ok, sectionMode] at h
  obtain ⟨depResult, hDep, h⟩ := bind_eq_ok h
  cases depResult with
  | none =>
    simp only [core.option.Option.ok_or, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
  | some depResult =>
    obtain ⟨dep, index, installed⟩ := depResult
    simp only [core.option.Option.ok_or, bind_ok] at h
    obtain ⟨slot, hSlot, h⟩ := bind_eq_ok h
    cases slot with
    | some slot =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨hRef, hState⟩ := Prod.mk.inj (Result.ok_injective h)
      cases core.result.Result.Ok.inj hRef
      exact ⟨dep, installed, hDep, .inl ⟨hSlot, by cases hState; rfl⟩⟩
    | none =>
      obtain ⟨ordinal, hOrdinal, h⟩ := bind_eq_ok h
      cases ordinal with
      | Err _ => cases Result.ok_injective h
      | Ok slot =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        simp only [lift, alloc.sync.Arc.clone, bind_ok] at h
        obtain ⟨imports, hImports, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨hRef, hState⟩ := Prod.mk.inj (Result.ok_injective h)
        cases core.result.Result.Ok.inj hRef
        exact ⟨dep, installed, hDep, .inr ⟨hSlot, hOrdinal, by cases hState; exact vec_push_val hImports⟩⟩

end Layered.Check.ModuleCodec
