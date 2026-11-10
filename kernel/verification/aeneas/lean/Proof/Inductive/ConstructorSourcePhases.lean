import Proof.Inductive.GenerateNestedInstallation
import Proof.Inductive.ConstructorTelescopeTyping
import Proof.Inductive.PhaseSourceIssuance

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- The executed signature-checking phase for the original constructors. Ordinary
blocks use the full constructor loop; nested blocks recheck the original
signatures after the auxiliary declarations have been rolled back. -/
structure ConstructorSignaturePhase (constructors : Slice inductive.Ctor) where
  before : check.Checker
  after : check.Checker
  parameters : Slice U32
  checking :
    (∃ inds levels result sourceNames reflexive,
      inductive.check_ctors before constructors inds parameters levels result sourceNames =
        ok (.Ok reflexive, after)) ∨
    inductive.ctor_types before constructors = ok (.Ok (), after)

/-- The actual signature phase issues every constructor's persistent source
certificate. Its final invariant and all reused-store bounds follow from its
entry state and the executed checks. -/
theorem ConstructorSignaturePhase.source_certificates {constructors names}
    (phase : ConstructorSignaturePhase constructors)
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names phase.before)
    (bounds : CheckerPhaseBounds state.ghost phase.before.en.s)
    (sources : inductive.Ctor → ConLeche.Expr)
    (readings : ∀ ctor ∈ constructors.val,
      ExprReads phase.before.en.t phase.before.en.env noLocals ctor.d.ty (sources ctor))
    (parameters : ∀ parameter ∈ phase.parameters.val, ∃ expression,
      ExprReads phase.before.en.t phase.before.en.env (localTypes state.context) parameter expression) :
    ∃ target : ConstructorState names phase.after, ConstructorStateExtension state target ∧
      CheckerPhaseBounds target.ghost phase.after.en.s ∧
      ∀ ctor ∈ constructors.val,
        Nonempty (CheckedConstructorType target.world state.frame.params ctor.d.ty) := by
  rcases phase.checking with ⟨inds, levels, result, sourceNames, reflexive, call⟩ | call
  · obtain ⟨target, growth, certificates⟩ := check_ctors_concrete_typing core readback gate state
      sources readings parameters call
    exact ⟨target, growth, growth.bounds bounds, certificates⟩
  · exact ctor_types_source_certificates core readback gate state bounds
      (fun ctor member => ⟨sources ctor, readings ctor member⟩) call

/-- Successful ordinary generation retains the exact constructor-loop call on
the original constructor list, before recursor generation and activation. -/
theorem generate_constructor_signature_phase
    {before after inds constructors recnames declarations recursive reflexive}
    (run : inductive.generate before inds constructors recnames =
      ok (.Ok (declarations, recursive, reflexive), after)) :
    Nonempty (ConstructorSignaturePhase constructors) := by
  unfold inductive.generate at run
  obtain ⟨iter, iteration, run⟩ := bind_eq_ok run
  cases Result.ok_injective iteration
  obtain ⟨mapped, mapping, run⟩ := bind_eq_ok run
  cases Result.ok_injective mapping
  obtain ⟨names, collection, run⟩ := bind_eq_ok run
  obtain ⟨first, head, run⟩ := bind_eq_ok run
  iterate 6
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    try dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
  obtain ⟨⟨typeResult, checker, params⟩, types, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at run
  try dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
  cases typeResult with
  | Err error => simp at run
  | Ok level =>
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨formerResult, withFormers⟩, formers, run⟩ := bind_eq_ok run
    try dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
    cases formerResult with
    | Err error => simp at run
    | Ok success =>
      iterate 3
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        try dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
      obtain ⟨⟨ctorResult, checked⟩, checking, run⟩ := bind_eq_ok run
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      cases ctorResult with
      | Err error => simp at run
      | Ok flag => exact ⟨⟨_, checked, _, .inl ⟨_, _, _, _, flag, checking⟩⟩⟩

/-- Successful ordinary or nested generation exposes a real checking phase for
every original constructor signature. Nested rechecking occurs before restored
recursors are declared, independently of auxiliary constructor checks. -/
theorem generate_nested_constructor_signature_phase
    {before after inds constructors recnames declarations recursive reflexive nestedCount records}
    (run : inductive.generate_nested before inds constructors recnames records =
      ok (.Ok (declarations, recursive, reflexive, nestedCount), after)) :
    Nonempty (ConstructorSignaturePhase constructors) := by
  rcases generate_nested_installation run with ⟨expanded, baseline, ordinary⟩ | nested
  · exact generate_constructor_signature_phase ordinary
  · obtain ⟨nested, naming, prepared, temporary, restored, auxiliaryNames, recmap,
      auxiliaryDecls, saved, first, names, namingCall, generation, restoration,
      snapshot, baseline, head, namesEq, trace, ⟨start, finish, originalTypes⟩, recursors, activation⟩ := nested
    obtain ⟨checker, checked, created, checking, sequence, returned⟩ := check_ctor_types_spec originalTypes
    exact ⟨⟨checker, checked, Slice.from [] (by simp), .inr checking⟩⟩

end Kernel.Proof.Inductive
