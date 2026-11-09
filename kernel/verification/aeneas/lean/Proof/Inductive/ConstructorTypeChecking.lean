import Proof.Inductive.CheckSequence
import Proof.Inductive.IteratorRemaining
import Proof.Inductive.CheckerCreation

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

open Nbe

/-- The constructor-type loop fully checks precisely the remaining signatures, in input order. -/
theorem ctor_types_loop_spec :
    ∀ iter before after, inductive.ctor_types_loop iter before = ok (.Ok (), after) →
      CheckSequence before ((iter.slice.val.drop iter.i).map (fun ctor => (.sort, ctor.d.ty))) after := by
  partial_induct inductive.ctor_types_loop
  intro rec ih iter before after h
  dsimp only at h
  obtain ⟨⟨item, next⟩, hn, h⟩ := bind_eq_ok h
  have remaining := slice_next_remaining inductive.Ctor _ _ _ hn
  cases item with
  | none =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases Result.ok_injective h
    dsimp only at remaining ⊢
    rw [remaining]
    exact .nil
  | some ctor =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨⟨result, middle⟩, inference, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok level =>
      dsimp only at remaining ⊢
      rw [remaining, List.map_cons]
      exact .cons (.sort inference) (ih _ _ _ h)

/-- The public constructor-type checker fully checks every signature. -/
theorem ctor_types_spec {before after constructors}
    (h : inductive.ctor_types before constructors = ok (.Ok (), after)) :
    CheckSequence before (constructors.val.map (fun ctor => (.sort, ctor.d.ty))) after := by
  unfold inductive.ctor_types at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  simpa only [List.drop_zero] using ctor_types_loop_spec _ _ _ h

/-- Every constructor signature has full typing evidence and an inferred type reducing to a structurally read sort in the final term world. -/
theorem ctor_types_refines {W names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (gate : Needs.NativeTermsFrame) (readback : Needs.Readback names)
    {before after constructors G Δ σ context}
    (h : inductive.ctor_types before constructors = ok (.Ok (), after))
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (hw : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeInput : ∀ entry ∈ (constructors.val.map (fun ctor => (CheckKind.sort, ctor.d.ty))), Needs.TermScoping W Δ entry.2) :
    CheckerPost W names G Δ before.en (.Ok (), after.en) ambient.assignment
      (fun world d _ _ _ => List.Forall
        (CheckEvidence world d σ after.en.t after.en.env (localTypes context))
        (constructors.val.map (fun ctor => (.sort, ctor.d.ty)))) :=
  (ctor_types_spec h).refines core gate readback inv closed ambient hw telescope root below scopeInput

/-- Constructor rechecking transfers the parser's actual stores into its fresh checker and back, retaining the complete ordered checking sequence. -/
theorem check_ctor_types_spec {before after params constructors}
    (h : inductive.check_ctor_types before params constructors = ok (.Ok (), after)) :
    ∃ checker checked,
      check.Checker.new before.t before.env before.checks params = ok checker ∧
      inductive.ctor_types checker constructors = ok (.Ok (), checked) ∧
      CheckSequence checker (constructors.val.map (fun ctor => (.sort, ctor.d.ty))) checked ∧
      after = {before with t := checked.en.t, checks := checked.en.s} := by
  unfold inductive.check_ctor_types at h
  obtain ⟨⟨terms, replacement⟩, takenTerms, h⟩ := bind_eq_ok h
  have termsEq : terms = before.t := mem_take_original takenTerms
  subst terms
  obtain ⟨⟨store, replacement⟩, takenStore, h⟩ := bind_eq_ok h
  have storeEq : store = before.checks := mem_take_original takenStore
  subst store
  obtain ⟨checker, created, h⟩ := bind_eq_ok h
  obtain ⟨⟨result, checked⟩, checking, h⟩ := bind_eq_ok h
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at h
  cases Result.ok_injective h
  exact ⟨checker, checked, created, checking, ctor_types_spec checking, rfl⟩

end Kernel.Proof.Inductive
