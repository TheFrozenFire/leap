import Proof.Inductive.DeclareInductives
import Proof.Inductive.DeclareConstructors
import Proof.Inductive.RollbackDeclarations
import Proof.Inductive.ConstructorCheckingFrame
import Proof.Inductive.RestoredCheckingFrame
import Proof.Inductive.ComputationCheckingFrame
import Proof.Inductive.GenerationDeclarations
import Proof.Inductive.NestedPreparationFrame
import Proof.Inductive.IteratorQuantifiers

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- The nested generator's installation boundary: auxiliary recursors are generated and restored, the saved declaration map is recovered, and only the original formers, constructors and restored recursors are installed afterwards. -/
def NestedReinstallation (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (recnames : Slice U32) (decls : alloc.vec.Vec env.Decl)
    (recursive reflexive : Bool) (before after : parse.Input) : Prop :=
  ∃ nested naming prepared temporary restored auxiliaryNames recmap auxiliaryDecls saved first names,
    inductive.Nested.recursor_names nested naming inds recnames =
      ok (.Ok (auxiliaryNames, recmap), prepared) ∧
    inductive.generate prepared nested.inds.deref nested.ctors.deref auxiliaryNames.deref =
      ok (.Ok (auxiliaryDecls, recursive, reflexive), temporary) ∧
    inductive.Nested.restore_recursors nested temporary auxiliaryDecls recmap.deref =
      ok (.Ok decls, restored) ∧
    saved = prepared.env.decls ∧
    prepared.env.decls = before.env.decls ∧
    Slice.index_usize inds 0#usize = ok first ∧ names.val = inds.val.map (·.d.name) ∧
    DeclarationAdditions {restored.env with decls := saved} after.env
      ((inds.val.map (formerDeclaration first.params names recursive) ++
        ctors.val.map (constructorDeclaration first.params)) ++ decls.val) ∧
    (∃ constructorInput constructorOutput,
      inductive.check_ctor_types constructorInput first.d.params ctors = ok (.Ok (), constructorOutput)) ∧
    RecursorDeclarations decls.val ∧
    ∃ checking, Nonempty (CheckedRuleActivation checking after decls.deref)

/-- A successful nested generator either uses ordinary generation directly or rolls back temporary declarations, checks the original constructors, and validates restored recursors before activating their rules. -/
theorem generate_nested_installation {before after inds ctors recnames decls recursive reflexive nestedCount records}
    (h : inductive.generate_nested before inds ctors recnames records = ok (.Ok (decls, recursive, reflexive, nestedCount), after)) :
    (∃ expanded, expanded.env.decls = before.env.decls ∧
      inductive.generate expanded inds ctors recnames = ok (.Ok (decls, recursive, reflexive), after)) ∨
      NestedReinstallation inds ctors recnames decls recursive reflexive before after := by
  unfold inductive.generate_nested at h
  obtain ⟨⟨created, expanded⟩, creation, h⟩ := bind_eq_ok h
  cases created with
  | Err error => simp at h
  | Ok initial =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨⟨replaced, nested, translated⟩, replacement, h⟩ := bind_eq_ok h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases replaced with
    | Err error => simp at h
    | Ok unit =>
      cases records
      case' Generated => simp only [bind_ok] at h
      case' Export exported =>
        dsimp! only at h
        simp only [Aeneas.Std.bind_assoc] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨mismatch, _⟩, _, h⟩ := bind_eq_ok h
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        cases mismatch
        case true =>
          simp only [↓reduceIte, Aeneas.Std.bind_assoc] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          simp at h
        case' false => simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h
      all_goals
        split at h
        · obtain ⟨⟨generated, ordinaryAfter⟩, generation, h⟩ := bind_eq_ok h
          dsimp! only at h
          cases generated with
          | Err error => simp at h
          | Ok result =>
            rcases result with ⟨ordinaryDecls, ordinaryRecursive, ordinaryReflexive⟩
            cases Result.ok_injective h
            refine .inl ⟨translated, ?_, generation⟩
            exact ((replace_ctors_declarations replacement).trans
              (congrArg env.Environment.decls (nested_new_environment creation)))
        · obtain ⟨counted, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨named, prepared⟩, naming, h⟩ := bind_eq_ok h
          dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          cases named with
          | Err error => simp at h
          | Ok named =>
            rcases named with ⟨auxiliaryNames, recmap⟩
            dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
            obtain ⟨saved, snapshot, h⟩ := bind_eq_ok h
            simp only [alloc.sync.Arc.clone, lift] at snapshot
            obtain ⟨⟨generated, temporary⟩, generation, h⟩ := bind_eq_ok h
            dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
            cases generated with
            | Err error => simp at h
            | Ok generated =>
              rcases generated with ⟨auxiliaryDecls, recursive', reflexive'⟩
              dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
              obtain ⟨⟨restoredDecls, restored⟩, restoration, h⟩ := bind_eq_ok h
              dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
              cases restoredDecls with
              | Err error => simp at h
              | Ok restoredDecls =>
                obtain ⟨store, _, h⟩ := bind_eq_ok h
                obtain ⟨⟨formerResult, withFormers⟩, formers, h⟩ := bind_eq_ok h
                dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                cases formerResult with
                | Err error => simp at h
                | Ok unit =>
                  obtain ⟨first, head, h⟩ := bind_eq_ok h
                  obtain ⟨⟨ctorResult, withConstructors⟩, constructors, h⟩ := bind_eq_ok h
                  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                  cases ctorResult with
                  | Err error => simp at h
                  | Ok unit =>
                    obtain ⟨parameters, copiedParameters, h⟩ := bind_eq_ok h
                    have parametersEq := Reader.vec_clone_result (clone := core.clone.CloneU32)
                      (fun _ => rfl) copiedParameters
                    subst parameters
                    obtain ⟨⟨typeResult, checkedTypes⟩, typeChecks, h⟩ := bind_eq_ok h
                    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                    cases typeResult with
                    | Err error => simp at h
                    | Ok unit =>
                      obtain ⟨stripped, stripping, h⟩ := bind_eq_ok h
                      obtain ⟨⟨recResult, installed⟩, recursors, h⟩ := bind_eq_ok h
                      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                      cases recResult with
                      | Err error => simp at h
                      | Ok unit =>
                        obtain ⟨⟨restoredResult, checkedRestored⟩, restoredChecks, h⟩ := bind_eq_ok h
                        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                        cases restoredResult with
                        | Err error => simp at h
                        | Ok unit =>
                          obtain ⟨⟨rulesResult, checkedRules⟩, rulesChecks, h⟩ := bind_eq_ok h
                          dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                          cases rulesResult with
                          | Err error => simp at h
                          | Ok unit =>
                            obtain ⟨activated, activation, h⟩ := bind_eq_ok h
                            cases Result.ok_injective h
                            obtain ⟨names, formerEnv, namesEq, formerFrame, formerTrace⟩ :=
                              declare_inductives_spec head formers
                            obtain ⟨ctorEnv, ctorFrame, ctorTrace⟩ := declare_constructors_spec constructors
                            obtain ⟨recEnv, recFrame, recTrace⟩ := declare_spec recursors
                            have typeFrame := check_ctor_types_frame typeChecks
                            have restoredFrame := check_all_restored_frame restoredChecks
                            have rulesFrame := check_computation_rules_frame rulesChecks
                            refine .inr ⟨counted, translated, prepared, temporary, restored,
                              auxiliaryNames, recmap, auxiliaryDecls, saved, first, names,
                              naming, generation, restoration,
                              (Result.ok_injective snapshot).symm,
                              ?_, head, namesEq, ?_, ⟨withConstructors, checkedTypes, typeChecks⟩, ?_, checkedRestored, ⟨⟨checkedRules, rulesChecks, activation⟩⟩⟩
                            · exact ((nested_recursor_names_declarations naming).trans
                                ((replace_ctors_declarations replacement).trans
                                  (congrArg env.Environment.decls (nested_new_environment creation))))
                            ·
                              have ctrace : Insertions formerEnv ctorEnv
                                  (ctors.val.map (constructorDeclaration first.params)) := by
                                simpa only [formerFrame] using ctorTrace
                              obtain ⟨activeEnv, store, activeFrame, activeTrace, reset⟩ := install_rules_spec activation
                              have checkingEnv : checkedRules.env = recEnv :=
                                (congrArg parse.Input.env rulesFrame).trans
                                  ((congrArg parse.Input.env restoredFrame).trans
                                    (congrArg parse.Input.env recFrame))
                              have activeTrace' : Overrides recEnv activeEnv decls.val := by
                                simpa only [checkingEnv, alloc.vec.Vec.deref, Slice.from_val] using activeTrace
                              have recEffect := recTrace.effect.activate activeTrace' (by
                                simpa only [alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val] using
                                  (without_rules_names stripping).symm)
                              have rtrace : DeclarationAdditions ctorEnv activeEnv decls.val := by
                                have typeEnv := congrArg parse.Input.env typeFrame
                                change checkedTypes.env = withConstructors.env at typeEnv
                                have constructorEnv : withConstructors.env = ctorEnv :=
                                  congrArg parse.Input.env ctorFrame
                                simpa only [typeEnv, constructorEnv, alloc.vec.Vec.deref,
                                  alloc.vec.Vec.val, Slice.from_val] using recEffect
                              have combined := (formerTrace.append ctrace).effect.append rtrace
                              have finalEnv : after.env = activeEnv := by rw [activeFrame]
                              rw [finalEnv]
                              simpa only [alloc.vec.Vec.deref] using combined
                            · simpa only [alloc.vec.Vec.deref, Slice.from_val] using check_computation_rules_kinds rulesChecks

/-- Nested generation installs exactly the original formers, original constructors and returned restored recursors. Every binding in the original input survives, and no temporary auxiliary declaration leaks through rollback. -/
theorem generate_nested_declarations {before after inds ctors recnames decls recursive reflexive nestedCount records}
    (h : inductive.generate_nested before inds ctors recnames records = ok (.Ok (decls, recursive, reflexive, nestedCount), after)) :
    ∃ first names, Slice.index_usize inds 0#usize = ok first ∧
      names.val = inds.val.map (·.d.name) ∧
      DeclarationAdditions before.env after.env
        ((inds.val.map (formerDeclaration first.params names recursive) ++
          ctors.val.map (constructorDeclaration first.params)) ++ decls.val) ∧
      ∃ checking, Nonempty (CheckedRuleActivation checking after decls.deref) := by
  rcases generate_nested_installation h with ⟨expanded, mapEq, ordinary⟩ | nested
  · obtain ⟨first, names, head, namesEq, effect, checking⟩ := generate_declarations ordinary
    exact ⟨first, names, head, namesEq, effect.maps (fun n => by unfold lookupDecl; rw [mapEq]) (fun _ => rfl), checking⟩
  · obtain ⟨nested, naming, prepared, temporary, restored, auxiliaryNames, recmap,
      auxiliaryDecls, saved, first, names, namingCall, generation, restoration,
      snapshot, baseline, head, namesEq, trace, originalTypes, recursors, checking⟩ := nested
    refine ⟨first, names, head, namesEq, trace.maps ?_ (fun _ => rfl), checking⟩
    intro n
    unfold lookupDecl
    rw [← baseline, ← snapshot]

/-- Accepted exported nested counts agree with the expansion count returned by generation. -/
theorem generate_nested_export_count {before after inds ctors recnames decls recursive reflexive nestedCount supplied}
    (h : inductive.generate_nested before inds ctors recnames (.Export supplied) =
      ok (.Ok (decls, recursive, reflexive, nestedCount), after)) :
    ∀ i ∈ inds.val, i.nested = nestedCount := by
  unfold inductive.generate_nested at h
  obtain ⟨⟨created, expanded⟩, _, h⟩ := bind_eq_ok h
  cases created with
  | Err error => simp at h
  | Ok initial =>
    dsimp! only at h
    obtain ⟨⟨replaced, nested, translated⟩, _, h⟩ := bind_eq_ok h
    dsimp! only at h
    cases replaced with
    | Err error => simp at h
    | Ok unit =>
      dsimp! only at h
      simp only [Aeneas.Std.bind_assoc] at h
      obtain ⟨iter, iteration, h⟩ := bind_eq_ok h
      cases Result.ok_injective iteration
      obtain ⟨⟨mismatch, rest⟩, comparison, h⟩ := bind_eq_ok h
      dsimp! only at h
      cases mismatch with
      | true =>
        simp only [↓reduceIte, Aeneas.Std.bind_assoc] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        simp at h
      | false =>
        have flags := slice_any_spec
          inductive.generate_nested.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndBool
          nested.mapping.len (fun i : inductive.Ind => i.nested != nested.mapping.len)
          (fun _ => rfl) _ _ _ comparison
        have agreed : ∀ i ∈ inds.val, i.nested = nested.mapping.len := by
          intro i member
          have equal := List.any_eq_false.mp flags.symm i (by simpa using member)
          exact UScalar.eq_of_val_eq (by simpa using equal)
        repeat' dependency_step h
        all_goals cases Result.ok_injective h <;> exact agreed

end Kernel.Proof.Inductive
