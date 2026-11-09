import Proof.Inductive.ComputationCheckingFrame
import Proof.Inductive.DeclareInductives
import Proof.Inductive.DeclareConstructors
import Proof.Inductive.NameDeclarationFrame
import Proof.Inductive.RuleInstallation
import Proof.Inductive.PreActivationChecks

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private abbrev nameIterator :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter inductive.Ind)
    inductive.generate.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndU32

private theorem collect_names_loop :
    ∀ iter acc out, alloc.vec.FromIteratorVec.iterToList nameIterator iter acc = ok out →
      out = acc.reverse ++ (iter.iter.slice.val.drop iter.iter.i).map (·.d.name) := by
  partial_induct alloc.vec.FromIteratorVec.iterToList
  intro rec ih iter acc out h
  dsimp only at h
  unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
    StdModel.mapIterator StdModel.mapNext at h
  dsimp only at h
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next hbound =>
    simp only [bind_ok,
      inductive.generate.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndU32.call_mut] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    simp only [bind_ok] at h
    change rec ⟨{ iter.iter with i := iter.iter.i + 1 }, ()⟩
      (iter.iter.slice.val[iter.iter.i].d.name :: acc) = ok out at h
    have hi := ih _ _ _ h
    rw [List.drop_eq_getElem_cons hbound, List.map_cons]
    simpa [List.reverse_cons, List.append_assoc] using hi
  · simp only [bind_ok] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    simp only [bind_ok] at h
    cases Result.ok_injective h
    have hi : iter.iter.slice.val.length ≤ iter.iter.i := by scalar_tac
    simp [List.drop_eq_nil_iff.mpr hi]

/-- The generated ordinary block collects its type-former names in source order. -/
theorem generate_names_spec {inds : Slice inductive.Ind} {names : alloc.vec.Vec U32}
    (h : core.iter.traits.iterator.Iterator.collect.default nameIterator
      (core.iter.traits.collect.FromIteratorVec U32) ⟨⟨inds, 0⟩, ()⟩ = ok names) :
    names.val = inds.val.map (·.d.name) := by
  unfold core.iter.traits.iterator.Iterator.collect.default
    core.iter.traits.collect.FromIteratorVec alloc.vec.FromIteratorVec.from_iter at h
  simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at h
  obtain ⟨list, collection, h⟩ := bind_eq_ok h
  have order := collect_names_loop _ _ _ collection
  split at h
  · cases Result.ok_injective h; simpa using order
  · simp at h

/-- Successful ordinary generation installs exactly the original type formers, original constructors and returned recursors, preserving every prior declaration. Elimination-universe name allocation contributes no declarations. -/
theorem generate_declarations {before after inds ctors recnames decls recursive reflexive}
    (h : inductive.generate before inds ctors recnames = ok (.Ok (decls, recursive, reflexive), after)) :
    ∃ first names, Slice.index_usize inds 0#usize = ok first ∧
      names.val = inds.val.map (·.d.name) ∧
      DeclarationAdditions before.env after.env
        ((inds.val.map (formerDeclaration first.params names recursive) ++
          ctors.val.map (constructorDeclaration first.params)) ++ decls.val) ∧
      ∃ checking, Nonempty (CheckedRuleActivation checking after decls.deref) := by
  unfold inductive.generate at h
  obtain ⟨iter, iteration, h⟩ := bind_eq_ok h
  cases Result.ok_injective iteration
  obtain ⟨mapped, mapping, h⟩ := bind_eq_ok h
  cases Result.ok_injective mapping
  obtain ⟨names, collection, h⟩ := bind_eq_ok h
  have namesEq := generate_names_spec collection
  obtain ⟨first, head, h⟩ := bind_eq_ok h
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
    obtain ⟨⟨formerResult, withFormers⟩, formers, h⟩ := bind_eq_ok h
    try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases formerResult with
    | Err error => simp at h
    | Ok _ =>
      iterate 3
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      obtain ⟨⟨ctorResult, checker'⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases ctorResult with
      | Err error => simp at h
      | Ok reflexive' =>
        obtain ⟨⟨declarationResult, withConstructors⟩, constructors, h⟩ := bind_eq_ok h
        try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        cases declarationResult with
        | Err error => simp at h
        | Ok _ =>
          iterate 3
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          obtain ⟨⟨propResult, propChecker⟩, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨checker'', k⟩, _, h⟩ := bind_eq_ok h
          try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          cases propResult with
          | Err error => simp at h
          | Ok onlyProp =>
            obtain ⟨⟨terms, eliminationEnv, recps, elim⟩, preparation, h⟩ := bind_eq_ok h
            have eliminationFrame : eliminationEnv.decls = withConstructors.env.decls := by
              cases onlyProp with
              | true => cases Result.ok_injective preparation; rfl
              | false =>
                obtain ⟨⟨fresh, environment⟩, freshCall, preparation⟩ := bind_eq_ok preparation
                obtain ⟨_, _, preparation⟩ := bind_eq_ok preparation
                obtain ⟨_, _, preparation⟩ := bind_eq_ok preparation
                cases Result.ok_injective preparation
                exact fresh_universe_declarations freshCall
            iterate 4
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
            obtain ⟨⟨generated, finalChecker⟩, _, h⟩ := bind_eq_ok h
            try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
            cases generated with
            | Err error => simp at h
            | Ok generated =>
              obtain ⟨stripped, stripping, h⟩ := bind_eq_ok h
              obtain ⟨⟨installedResult, installed⟩, installation, h⟩ := bind_eq_ok h
              try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
              cases installedResult with
              | Err error => simp at h
              | Ok _ =>
                obtain ⟨⟨checkedResult, checked⟩, checking, h⟩ := bind_eq_ok h
                try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                cases checkedResult with
                | Err error => simp at h
                | Ok _ =>
                  obtain ⟨activated, activation, h⟩ := bind_eq_ok h
                  cases Result.ok_injective h
                  obtain ⟨formerEnv, formerFrame, formerTrace⟩ := declare_checked_inductives_spec head formers
                  obtain ⟨ctorEnv, ctorFrame, ctorTrace⟩ := declare_constructors_spec constructors
                  obtain ⟨recEnv, recFrame, recTrace⟩ := declare_spec installation
                  have fe : DeclarationAdditions before.env withFormers.env
                      (inds.val.map (formerDeclaration first.params names recursive)) := by
                    have roundtrip : (⟨names.deref⟩ : alloc.vec.Vec U32) = names := by apply alloc.vec.Vec.ext; simp [alloc.vec.Vec.val, alloc.vec.Vec.deref]
                    simpa only [formerFrame, roundtrip] using formerTrace.effect
                  have ce : DeclarationAdditions withFormers.env withConstructors.env
                      (ctors.val.map (constructorDeclaration first.params)) := by
                    simpa only [ctorFrame] using ctorTrace.effect
                  obtain ⟨activeEnv, store, activeFrame, activeTrace, reset⟩ := install_rules_spec activation
                  have checkingEnv : checked.env = recEnv :=
                    (congrArg parse.Input.env (check_computation_rules_frame checking)).trans
                      (congrArg parse.Input.env recFrame)
                  have activeTrace' : Overrides recEnv activeEnv decls.val := by
                    simpa only [checkingEnv, alloc.vec.Vec.deref, Slice.from_val] using activeTrace
                  have activatedEffect := recTrace.effect.activate activeTrace' (by
                    simpa only [alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val] using
                      (without_rules_names stripping).symm)
                  have re : DeclarationAdditions withConstructors.env after.env decls.val := by
                    have finalEnv : after.env = activeEnv := by rw [activeFrame]
                    simpa only [alloc.vec.Vec.deref, Slice.from_val] using
                      activatedEffect.maps (congrArg (·.contents) eliminationFrame.symm)
                        (congrArg (fun e => e.decls.contents) finalEnv)
                  exact ⟨first, names, head, namesEq, (fe.append ce).append re,
                    installed, ⟨⟨checked, checking, activation⟩⟩⟩

end Kernel.Proof.Inductive
