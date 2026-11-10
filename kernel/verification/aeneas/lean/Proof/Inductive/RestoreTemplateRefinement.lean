import Proof.Inductive.RestoreListRefinement
import Proof.Inductive.ArgumentSlices

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Restoring template arguments performs precisely capture-avoiding lambda-prefix substitution, then applies the restored suffix. Each recursive restoration is needed only for one of the original argument expressions. -/
theorem restore_template_loop_refines {locals nested recmap m}
    (before : parse.Input) (out : U32) (after : parse.Input)
    (e f : U32) (args : small_args.Arguments) (n1 n2 : U32)
    (us : expr_ast.universe_args.UniverseArgs) (aux nf template current : U32)
    (s s1 : Slice U32) (iter : core.slice.iter.Iter U32)
    (source : ConLeche.Expr) (parameters suffix : List ConLeche.Expr)
    (restoreArguments : ∀ expr ∈ parameters ++ suffix, BodyRestorationAt nested recmap m locals expr)
    (model : RestorationReading before.t before.env locals nested recmap m)
    (hw : Terms.StoreInvariant before.t before.env locals)
    (templateRead : ExprReads before.t before.env locals current source)
    (argsWF : Terms.ArgsWF args)
    (parameterReads : List.Forall₂ (ExprReads before.t before.env locals)
      (iter.slice.val.drop iter.i) parameters)
    (suffixReads : List.Forall₂ (ExprReads before.t before.env locals)
      ((Terms.argsData args).drop nested.np.val) suffix)
    (h : inductive.Nested.restore_loop recmap nested before e f args n1 n2 us aux nf template current s s1 iter =
      ok (.Ok out, after)) :
    after = {before with t := after.t, checks := after.checks} ∧
    Terms.StoreInvariant after.t before.env locals ∧
    ReadingExtends before.t after.t before.env before.env ∧
    ∃ restoredParameters restoredSuffix body,
      List.Forall₂ (Restores m) parameters restoredParameters ∧
      List.Forall₂ (Restores m) suffix restoredSuffix ∧
      InstantiateLambda source restoredParameters body ∧
      ExprReads after.t before.env locals out (apps body restoredSuffix) := by
  unfold inductive.Nested.restore_loop at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next available =>
    change iter.i < iter.slice.val.length at available
    rw [List.drop_eq_getElem_cons available] at parameterReads
    cases parameterReads with
    | cons argumentRead remainingReads =>
      rename_i original remaining
      simp only [bind_ok] at h
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok, Aeneas.Std.bind_assoc] at h
      obtain ⟨node, indexed, h⟩ := bind_eq_ok h
      have stored : (arenaData before.t.scope.nodes)[current.val]? = some node := by
        simpa using Terms.node_index indexed hw.terms.nodes
      obtain ⟨actual, entry, shape⟩ := Terms.exprReads_node templateRead
      have equal := Option.some.inj (entry.symm.trans stored)
      subst node
      cases shape with
      | lam domainRead bodyRead =>
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        simp only [bind_ok, Aeneas.Std.bind_assoc] at h
        obtain ⟨⟨verdict, middle⟩, restorationCall, h⟩ := bind_eq_ok h
        cases verdict with
        | Err error => simp at h
        | Ok result =>
          obtain ⟨middleFrame, middleInvariant, firstGrowth, argument, argumentRead', restoredArgument⟩ :=
            restoreArguments _ (by simp) before middle _ result model hw argumentRead restorationCall
          have middleEnvironment : middle.env = before.env := by rw [middleFrame]
          dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          simp only [Aeneas.Std.bind_assoc] at h
          obtain ⟨⟨next, terms⟩, substitution, h⟩ := bind_eq_ok h
          have bodyRead' := bodyRead.mono firstGrowth
          rw [← middleEnvironment] at bodyRead'
          have argumentRead' : ExprReads middle.t middle.env locals result argument := by
            simpa only [middleEnvironment] using argumentRead'
          have middleInvariant : Terms.StoreInvariant middle.t middle.env locals := by
            simpa only [middleEnvironment] using middleInvariant
          obtain ⟨_, substitutionGrowth, _, substitutedRead⟩ :=
            Terms.terms_subst_of_memo middleInvariant.terms middleInvariant.scopes.subst bodyRead' argumentRead' substitution
          have substitutedInvariant := middleInvariant.subst_at bodyRead' argumentRead' substitution
          have firstGrowth' : ReadingExtends before.t terms before.env before.env :=
            Terms.readingExtends_trans firstGrowth (by simpa only [middleEnvironment] using substitutionGrowth)
          dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          simp only [bind_ok] at h
          obtain ⟨finalFrame, finalInvariant, tailGrowth, restoredParameters, restoredSuffix, body,
            parametersRestored, suffixRestored, instantiated, resultRead⟩ :=
            restore_template_loop_refines {middle with t := terms} out after e f args n1 n2 us aux nf template next s s1
              _ _ remaining suffix
              (fun expr member => restoreArguments expr (by simp only [List.mem_append, List.mem_cons] at member ⊢; tauto))
              (by simpa only [middleEnvironment] using model.mono firstGrowth')
              substitutedInvariant substitutedRead argsWF
              (by simpa only [middleEnvironment] using remainingReads.imp (fun _ _ r => r.mono firstGrowth'))
              (by simpa only [middleEnvironment] using suffixReads.imp (fun _ _ r => r.mono firstGrowth')) h
          refine ⟨?_, ?_, ?_, argument :: restoredParameters, restoredSuffix, body,
            .cons restoredArgument parametersRestored, suffixRestored, .cons instantiated, ?_⟩
          · rw [finalFrame, middleFrame]
          · simpa only [middleEnvironment] using finalInvariant
          · exact Terms.readingExtends_trans firstGrowth' (by simpa only [middleEnvironment] using tailGrowth)
          · simpa only [middleEnvironment, apps] using resultRead
      | _ =>
        simp only [bind_ok] at h
        obtain ⟨_, conversion, h⟩ := bind_eq_ok h
        obtain ⟨_, _, conversion⟩ := bind_eq_ok conversion
        cases Result.ok_injective conversion
        simp at h
  · next unavailable =>
    change ¬ iter.i < iter.slice.val.length at unavailable
    simp only [bind_ok] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    simp only [Aeneas.Std.bind_assoc] at h
    obtain ⟨view, viewCall, h⟩ := bind_eq_ok h
    obtain ⟨suffixView, sliceCall, h⟩ := bind_eq_ok h
    obtain ⟨⟨verdict, middle⟩, restorationCall, h⟩ := bind_eq_ok h
    cases verdict with
    | Err error => simp at h
    | Ok restored =>
      obtain ⟨middleFrame, middleInvariant, firstGrowth, restoredSuffix, suffixRestored, suffixRead⟩ :=
        restore_all_refines (xs := suffix) (fun expr member => restoreArguments expr (by simp [member])) model hw
          (by simpa only [argument_suffix argsWF viewCall sliceCall] using suffixReads) restorationCall
      have middleEnvironment : middle.env = before.env := by rw [middleFrame]
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      simp only [Aeneas.Std.bind_assoc] at h
      obtain ⟨⟨result, terms⟩, application, h⟩ := bind_eq_ok h
      have templateRead' : ExprReads middle.t middle.env locals current source := by
        simpa only [middleEnvironment] using templateRead.mono firstGrowth
      have suffixRead' : List.Forall₂ (ExprReads middle.t middle.env locals) restored.val restoredSuffix := by
        simpa only [middleEnvironment] using suffixRead
      have middleTerms : Terms.TermsWF middle.t middle.env locals := by
        simpa only [middleEnvironment] using middleInvariant.terms
      obtain ⟨applicationGrowth, resultRead⟩ := Terms.apps_spec (args := restored.deref) middleTerms templateRead'
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using suffixRead') application
      have applicationInvariant :=
        (by simpa only [middleEnvironment] using middleInvariant : Terms.StoreInvariant middle.t middle.env locals).apps
          (by simpa only [middleEnvironment] using model.names) templateRead' (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using suffixRead') application
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      simp only [bind_ok] at h
      cases Result.ok_injective h
      have exhausted : iter.slice.val.length ≤ iter.i := Nat.le_of_not_gt unavailable
      rw [List.drop_eq_nil_iff.mpr exhausted] at parameterReads
      cases parameterReads
      refine ⟨?_, ?_, ?_, [], restoredSuffix, source, .nil, suffixRestored, .nil, ?_⟩
      · rw [middleFrame]
      · simpa only [middleEnvironment] using applicationInvariant
      · exact Terms.readingExtends_trans firstGrowth (by simpa only [middleEnvironment] using applicationGrowth)
      · simpa only [middleEnvironment, apps] using resultRead
termination_by iter.slice.val.length - iter.i
decreasing_by omega

end Kernel.Proof.Inductive
