import Layered.Session.BlockMeta
import Layered.Session.TermsGrow

/-!
# Validating the block's names

`inductive::validate_all` (`inductive.rs:820-836`) checks, for each name it revisits, the dependencies of its type
and of its recursor rules' right-hand sides, captures the context and validates the row's signature on the terms.
On every outcome it writes only dependency fields, the context fields and grown terms.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- A dependency step keeps the recording flag. -/
theorem UndoStep.recording {a b : parse.Input} (h : UndoStep b a) : b.recording_deps = a.recording_deps := by
  obtain ⟨_, _, _, _, e⟩ := h.shape; rw [e]

/-- The rule loop of `validate_all` checks each rule's right-hand side's dependencies. -/
theorem validate_rules_undo (n0 : U32)
    (iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global)
    (name1 : U32) (decl : alloc.sync.Arc env.Decl) (i i1 i2 i3 : Usize)
    (rules : alloc.vec.Vec env.Rule) (b : Bool) (i4 i5 : U32) (v : alloc.vec.Vec U32) (i6 : U32)
    (b1 b2 : Bool) (o : Option (alloc.sync.Arc env.Identity)) :
    ∀ iter (input : parse.Input) s,
      inductive.validate_all_loop0_loop0 iter input n0 iter1 name1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o
        = Result.ok s → input.recording_deps = false → UndoStep (litOut s) input := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter input s h hrec
  obtain ⟨⟨o1, iter2⟩, _, h⟩ := bind_eq_ok h
  cases o1 with
  | none => cases Result.ok_injective h; exact UndoStep.refl _
  | some rule =>
    obtain ⟨⟨r, input1⟩, hcd, h⟩ := bind_eq_ok h
    have st := check_dependencies_undo hrec hcd
    cases r with
    | Ok _ => exact st.trans (ih _ _ _ h (by rw [st.recording]; exact hrec))
    | Err _ => cases Result.ok_injective h; exact st

/-- One revisited name: its dependency checks, a context capture and its signature's validation. -/
theorem validate_all_loop_step (hArc : ArcGetMutLaw) {U : U32 → Prop} :
    ∀ (iter : std.collections.hash.set.IntoIter U32 alloc.alloc.Global) (input : parse.Input) res,
      inductive.validate_all_loop0 iter input = Result.ok res → input.recording_deps = false →
      TrackedFrame U res.2 input := by
  sorry

/-- `inductive::validate_all` (`inductive.rs:820-836`) outside recording writes only dependency fields, the context
fields and grown terms, on every outcome. -/
theorem validate_all_step (hArc : ArcGetMutLaw) {U : U32 → Prop} {inp inp' : parse.Input}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrec : inp.recording_deps = false) (h : inductive.validate_all inp used = Result.ok (r, inp')) :
    TrackedFrame U inp' inp := by
  unfold inductive.validate_all at h
  obtain ⟨iter, _, h⟩ := bind_eq_ok h
  exact validate_all_loop_step hArc _ inp (r, inp') h hrec

end Layered.Session
