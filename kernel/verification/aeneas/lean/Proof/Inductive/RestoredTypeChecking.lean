import Proof.Inductive.CheckSequence
import Proof.Inductive.IteratorRemaining
import Proof.Inductive.CheckerCreation

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

open Nbe

/-- The checks of a restored declaration: its signature must be a type and every recursor right-hand side is fully inferred. -/
def restoredTypeChecks (d : env.Decl) : List (CheckKind × U32) :=
  (.sort, d.ty) :: match d.kind with
    | .Recursor _ _ _ _ rules _ _ => rules.val.map (fun rule => (.term, rule.rhs))
    | _ => []

/-- The restored-rule loop checks every remaining right-hand side in order. Its early-return branch always carries a Rust error. -/
theorem restored_types_loop_spec :
    ∀ iter before out, inductive.restored_types_loop iter before = ok out →
      match out with
      | .inl after => CheckSequence before
          ((iter.slice.val.drop iter.i).map (fun rule => (.term, rule.rhs))) after
      | .inr (result, _) => result ≠ .Ok () := by
  partial_induct inductive.restored_types_loop
  intro rec ih iter before out h
  dsimp only at h
  obtain ⟨⟨item, next⟩, hn, h⟩ := bind_eq_ok h
  have remaining := slice_next_remaining env.Rule _ _ _ hn
  cases item with
  | none =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases Result.ok_injective h
    dsimp only at remaining ⊢
    rw [remaining]
    exact .nil
  | some rule =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨⟨result, middle⟩, inference, h⟩ := bind_eq_ok h
    cases result with
    | Err error =>
      cases Result.ok_injective h
      simp
    | Ok type =>
      have tail := ih _ _ _ h
      cases out with
      | inl after =>
        dsimp only at remaining ⊢
        rw [remaining, List.map_cons]
        exact .cons (.term inference) tail
      | inr result => exact tail

/-- Successful restored-declaration checking performs precisely its full signature and right-hand-side checks. -/
theorem restored_types_spec {before after declaration}
    (h : inductive.restored_types before declaration = ok (.Ok (), after)) :
    CheckSequence before (restoredTypeChecks declaration) after := by
  unfold inductive.restored_types at h
  obtain ⟨⟨result, middle⟩, inference, h⟩ := bind_eq_ok h
  cases result with
  | Err error => simp at h
  | Ok level =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases kind : declaration.kind <;> simp only [kind] at h
    all_goals try {
      cases Result.ok_injective h
      exact .cons (.sort inference) (by simp only [restoredTypeChecks, kind]; exact .nil) }
    case Recursor np ni nm minors rules k parent =>
      simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, core.slice.Slice.iter, bind_ok] at h
      obtain ⟨out, loop, h⟩ := bind_eq_ok h
      have checked := restored_types_loop_spec _ _ _ loop
      cases out with
      | inr result =>
        cases Result.ok_injective h
        exact (checked rfl).elim
      | inl final =>
        cases Result.ok_injective h
        apply CheckSequence.cons (.sort inference)
        simpa [restoredTypeChecks, kind, alloc.vec.Vec.val] using checked

/-- All restored signature and right-hand-side checks establish full evidence in the final extended world, with exact inferred-type read-backs and structural universes. -/
theorem restored_types_refines {W names}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (extension : Needs.EnginePostTermsExtend names) (readback : Needs.Readback names)
    {before after declaration G Δ σ context}
    (h : inductive.restored_types before declaration = ok (.Ok (), after))
    (inv : Inv W G Δ names before.en) (closed : W.Closed)
    (ambient : AmbientLocals context)
    (hw : Terms.TermsWF before.en.t before.en.env ambient.assignment)
    (telescope : LocalContextReads before.en.t before.en.env before.en.locals.val context)
    (root : EnvRep (Rd.ofEngine names before.en) nbe.ROOT σ) (below : σ.Below Δ.depth)
    (scopeInput : ∀ entry ∈ (restoredTypeChecks declaration), Needs.TermScoping W Δ entry.2) :
    CheckerPost W names G Δ before.en (.Ok (), after.en) ambient.assignment
      (fun world d _ _ _ => List.Forall
        (CheckEvidence world d σ after.en.t after.en.env (localTypes context)) (restoredTypeChecks declaration)) :=
  (restored_types_spec h).refines core extension readback inv closed ambient hw telescope root below scopeInput

/-- The parser wrapper transfers exactly its syntax and checking store into a fresh checker, executes all restored-type checks, and transfers the resulting stores back. -/
theorem check_restored_spec {before after declaration}
    (h : inductive.check_restored before declaration = ok (.Ok (), after)) :
    ∃ checker checked,
      check.Checker.new before.t before.env before.checks declaration.params = ok checker ∧
      CheckSequence checker (restoredTypeChecks declaration) checked ∧
      after = {before with t := checked.en.t, checks := checked.en.s} := by
  unfold inductive.check_restored at h
  obtain ⟨⟨terms, replacement⟩, takenTerms, h⟩ := bind_eq_ok h
  have termsEq : terms = before.t := mem_take_original takenTerms
  subst terms
  obtain ⟨⟨store, replacement⟩, takenStore, h⟩ := bind_eq_ok h
  have storeEq : store = before.checks := mem_take_original takenStore
  subst store
  obtain ⟨params, copied, h⟩ := bind_eq_ok h
  have paramsEq := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) copied
  subst params
  obtain ⟨checker, created, h⟩ := bind_eq_ok h
  obtain ⟨⟨result, checked⟩, checking, h⟩ := bind_eq_ok h
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at h
  cases Result.ok_injective h
  exact ⟨checker, checked, created, restored_types_spec checking, rfl⟩

/-- Ordered restored-declaration checks, each with its actual fresh checker and exact transfer of syntax and checking storage back to the parser. -/
inductive RestoredChecks : parse.Input → List env.Decl → parse.Input → Prop
  | nil {input} : RestoredChecks input [] input
  | cons {before middle after declaration rest checker checked} :
      check.Checker.new before.t before.env before.checks declaration.params = ok checker →
      CheckSequence checker (restoredTypeChecks declaration) checked →
      middle = {before with t := checked.en.t, checks := checked.en.s} →
      RestoredChecks middle rest after → RestoredChecks before (declaration :: rest) after

/-- The restored-declaration loop checks every remaining declaration in input order. -/
theorem check_all_restored_loop_spec :
    ∀ iter before after,
      inductive.check_all_restored_loop iter before = ok (.Ok (), after) →
      RestoredChecks before (iter.slice.val.drop iter.i) after := by
  partial_induct inductive.check_all_restored_loop
  intro rec ih iter before after h
  dsimp only at h
  obtain ⟨⟨item, next⟩, step, h⟩ := bind_eq_ok h
  have remaining := slice_next_remaining env.Decl _ _ _ step
  cases item with
  | none =>
    cases Result.ok_injective h
    dsimp only at remaining ⊢
    rw [remaining]
    exact .nil
  | some declaration =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨⟨result, middle⟩, call, h⟩ := bind_eq_ok h
    cases result with
    | Err error => simp at h
    | Ok unit =>
      obtain ⟨checker, checked, creation, checking, transfer⟩ := check_restored_spec call
      have tail := ih _ _ _ h
      dsimp only at remaining ⊢
      rw [remaining]
      exact .cons creation checking transfer tail

/-- Public restored-block checking executes all signature and rule checks with their actual checker initialization and store transfers. -/
theorem check_all_restored_spec {before after declarations}
    (h : inductive.check_all_restored before declarations = ok (.Ok (), after)) :
    RestoredChecks before declarations.val after := by
  unfold inductive.check_all_restored at h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h
  simpa only [List.drop_zero] using check_all_restored_loop_spec _ _ _ h

end Kernel.Proof.Inductive
