import Proof.Inductive.RecursorGenerationMetadata
import Proof.Inductive.GenerationConstructorMetadata

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private theorem singleton_fields_zero {ctors : Slice inductive.Ctor} {ctor : inductive.Ctor}
    (count : Slice.len ctors = 1#usize)
    (first : Slice.index_usize ctors 0#usize = ok ctor)
    (zero : ctor.fields = 0#usize) :
    ∀ c ∈ ctors.val, c.fields = 0#usize := by
  have length : ctors.val.length = 1 := by simpa using congrArg UScalar.val count
  obtain ⟨selected, single⟩ := List.length_eq_one_iff.mp length
  have indexed : Slice.index_usize ctors 0#usize = ok selected := by
    simp [Slice.index_usize, single, Slice.getElem?_Usize_eq]
  have equal : selected = ctor := Result.ok_injective (indexed.symm.trans first)
  intro c member
  rw [single] at member
  obtain rfl := List.mem_singleton.mp member
  simpa only [equal] using zero

/-- The actual generation guard enables K only for one family and one constructor with zero declared fields. -/
private theorem generate_k_guard {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {checker out : check.Checker} {result : U32} {k : Bool}
    (call : (if Slice.len inds = 1#usize then do
      let proposition ← universe.Terms.level_eq checker.en.t result 0#u32
      if proposition then
        if Slice.len ctors = 1#usize then do
          let ctor ← Slice.index_usize ctors 0#usize
          ok (checker, decide (ctor.fields = 0#usize))
        else ok (checker, false)
      else ok (checker, false)
      else ok (checker, false)) = ok (out, k)) :
    k = true → inds.val.length = 1 ∧ ctors.val.length = 1 ∧
      ∀ ctor ∈ ctors.val, ctor.fields = 0#usize := by
  split at call
  · next oneInd =>
    obtain ⟨proposition, _, call⟩ := bind_eq_ok call
    cases proposition with
    | false => cases Result.ok_injective call; simp
    | true =>
      simp only [↓reduceIte] at call
      split at call
      · next oneCtor =>
        obtain ⟨ctor, first, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        intro positive
        have zero : ctor.fields = 0#usize := by simpa using positive
        exact ⟨by simpa using congrArg UScalar.val oneInd,
          by simpa using congrArg UScalar.val oneCtor,
          singleton_fields_zero oneCtor first zero⟩
      · cases Result.ok_injective call; simp
  · cases Result.ok_injective call; simp

/-- Successful ordinary generation retains the actual constructor-field extractions used by its recursor rules, with one minor and argument vector per constructor. The certificates refer to the original source parents and constructor order. -/
theorem generate_recursor_arguments {before after inds ctors recnames decls recursive reflexive}
    (h : inductive.generate before inds ctors recnames = ok (.Ok (decls, recursive, reflexive), after)) :
    ∃ (k : Bool) (params : Slice U32) (arguments : alloc.vec.Vec ConstructorArguments),
      (k = true → inds.val.length = 1 ∧ ctors.val.length = 1 ∧
        ∀ ctor ∈ ctors.val, ctor.fields = 0#usize) ∧
      arguments.val.length = ctors.val.length ∧
      List.Forall₂ (ConstructorFieldsExtracted params) ctors.val arguments.val ∧
      ∀ declaration ∈ decls.val,
        RecursorDeclarationMetadata inds inds.val ctors arguments.deref (Slice.len ctors) k declaration := by
  unfold inductive.generate at h
  iterate 4
    obtain ⟨_, _, h⟩ := bind_eq_ok h
  iterate 6
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  obtain ⟨⟨typeResult, checker, params⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at h
  try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  cases typeResult with
  | Err error => simp at h
  | Ok level =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨formerResult, withFormers⟩, _, h⟩ := bind_eq_ok h
    try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases formerResult with
    | Err error => simp at h
    | Ok _ =>
      iterate 3
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      obtain ⟨⟨ctorResult, checker'⟩, ctorCall, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases ctorResult with
      | Err error => simp at h
      | Ok checkedCtors =>
        have shapesLength := check_ctors_shapes_length ctorCall
        obtain ⟨⟨declarationResult, withConstructors⟩, _, h⟩ := bind_eq_ok h
        try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        cases declarationResult with
        | Err error => simp at h
        | Ok _ =>
          iterate 3
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          obtain ⟨⟨propResult, propChecker⟩, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨guardChecker, k⟩, guardCall, h⟩ := bind_eq_ok h
          have shape := generate_k_guard guardCall
          try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          cases propResult with
          | Err error => simp at h
          | Ok onlyProp =>
            iterate 5
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
            obtain ⟨⟨generated, finalChecker⟩, call, h⟩ := bind_eq_ok h
            try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
            cases generated with
            | Err error => simp at h
            | Ok generated =>
              have certificate := recursor_generation_metadata (by simpa [alloc.vec.Vec.deref, Slice.from_val] using shapesLength) call
              obtain ⟨stripped, stripping, h⟩ := bind_eq_ok h
              obtain ⟨⟨installedResult, installed⟩, _, h⟩ := bind_eq_ok h
              try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
              cases installedResult with
              | Err error => simp at h
              | Ok _ =>
                obtain ⟨⟨checkedResult, checked⟩, _, h⟩ := bind_eq_ok h
                try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                cases checkedResult with
                | Err error => simp at h
                | Ok _ =>
                  obtain ⟨activated, activation, h⟩ := bind_eq_ok h
                  cases Result.ok_injective h
                  obtain ⟨parameters, arguments, count, extracted, metadata⟩ := certificate
                  exact ⟨k, parameters, arguments, shape, count, extracted, metadata⟩

end Kernel.Proof.Inductive
