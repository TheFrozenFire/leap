import Proof.Inductive.RestoreStructural
import Proof.Inductive.RestoreRecursorApplication
import Proof.Inductive.RestoreAuxiliaryApplication
import Proof.Inductive.RestoreConstructorTemplate
import Proof.Inductive.RestorationLookup
import Proof.Inductive.SpineExpressions
import Proof.Inductive.RestoreConstants

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Recursive nested restoration implements the mathematical finite substitution on every readable expression, preserving parser framing, appended readings and the complete term-store invariant. -/
theorem restore_body_refines {locals nested recmap m} (expr : ConLeche.Expr) :
    BodyRestorationAt nested recmap m locals expr := by
  have children : ∀ child : ConLeche.Expr, sizeOf child < sizeOf expr →
      BodyRestorationAt nested recmap m locals child := fun child small => restore_body_refines child
  intro before after handle result model hw input h
  unfold inductive.Nested.restore at h
  obtain ⟨⟨head, args⟩, spine, h⟩ := bind_eq_ok h
  obtain ⟨argsWF, headRead, argumentReads⟩ := Terms.spine_spec hw.terms.nodes input spine
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok, Terms.clone_node] at h
  obtain ⟨node, indexed, h⟩ := bind_eq_ok h
  have stored : (arenaData before.t.scope.nodes)[head.val]? = some node := by
    simpa using Terms.node_index indexed hw.terms.nodes
  generalize headEq : expr.getAppFn = sourceHead at headRead
  obtain ⟨actual, entry, shape⟩ := Terms.exprReads_node headRead
  have equal := Option.some.inj (entry.symm.trans stored)
  subst node
  cases shape with
  | @const key us nm levels nameRead levelsRead =>
    simp only [bind_ok, core.slice.Slice.iter, Aeneas.Std.bind_assoc] at h
    obtain ⟨⟨found, rest⟩, findCall, h⟩ := bind_eq_ok h
    have rawFind := slice_find_spec
      inductive.Nested.restore.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0PairU32U32Bool
      key (fun p : U32 × U32 => decide (p.1 = key)) (fun _ => rfl) _ _ _ findCall
    simp only [List.drop_zero] at rawFind
    have keyRead : CNameReads before.env key (ConLeche.Name.ofLeanName nm) := ⟨nm, nameRead, rfl⟩
    have selected := model.recursor_find keyRead
    rw [← rawFind] at selected
    cases found with
    | none =>
      cases recFind : m.recursors.find? (fun p => p.1 == ConLeche.Name.ofLeanName nm) with
      | some pair => simp [recFind, FindReading] at selected
      | none =>
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        simp only [bind_ok, core.slice.Slice.iter, Aeneas.Std.bind_assoc] at h
        obtain ⟨⟨familyRaw, familyRest⟩, familyCall, h⟩ := bind_eq_ok h
        have rawFamily := slice_find_spec
          inductive.Nested.restore.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared0PairU32U32Bool
          key (fun p : U32 × U32 => decide (p.1 = key)) (fun _ => rfl) _ _ _ familyCall
        simp only [List.drop_zero, alloc.vec.Vec.deref, Slice.from_val] at rawFamily
        have familySelection := model.family_find keyRead
        rw [← rawFamily] at familySelection
        cases familyRaw with
        | some raw =>
          cases familyFind : m.families.find? (fun f => f.auxiliary == ConLeche.Name.ofLeanName nm) with
          | none => simp [familyFind, FindReading] at familySelection
          | some family =>
            simp only [familyFind, FindReading] at familySelection
            have foundKey : raw.1 = key := by simpa using List.find?_some rawFamily.symm
            have nonzero : key ≠ 0#u32 := by simpa only [foundKey] using familySelection.1
            dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
            simp only [bind_ok, bne_iff_ne, nonzero, ↓reduceIte, Aeneas.Std.bind_assoc] at h
            rw [ite_eq_left nonzero] at h
            simp only [Aeneas.Std.bind_assoc] at h
            obtain ⟨values, viewArgs, h⟩ := bind_eq_ok h
            split at h
            · simp only [Aeneas.Std.bind_assoc] at h
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
              simp at h
            · next enough =>
              try simp only [Aeneas.Std.bind_assoc] at h
              obtain ⟨⟨templateHandle, middle⟩, binding, h⟩ := bind_eq_ok h
              try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
              try simp only [Aeneas.Std.bind_assoc] at h
              obtain ⟨initial, prefixCall, h⟩ := bind_eq_ok h
              obtain ⟨iter, iterCall, h⟩ := bind_eq_ok h
              obtain ⟨⟨verdict, final⟩, restoreCall, h⟩ := bind_eq_ok h
              try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
              simp only [bind_ok] at h
              cases Result.ok_injective h
              have continued : restoreAuxiliaryApplication nested before handle head args key us key raw.2 recmap =
                  ok (.Ok result, after) := by
                unfold restoreAuxiliaryApplication
                rw [viewArgs, bind_ok, ite_eq_right enough]
                rw [binding, bind_ok]
                dsimp! (config := {zeta := true, iota := true, proj := true}) only
                rw [prefixCall, bind_ok, iterCall, bind_ok, restoreCall, bind_ok]
                rfl
              obtain ⟨frame, invariant, growth, output, read, relation⟩ := restore_auxiliary_application_refines
                (levels := levels) (fun child mem => children child (spine_argument_smaller mem)) model hw argsWF
                familySelection.2.2 argumentReads recFind
                (by simp [Restoration.template, familyFind]) continued
              refine ⟨frame, invariant, growth, output, read, ?_⟩
              simpa only [← headEq, apps_spine] using relation
        | none =>
          cases familyFind : m.families.find? (fun f => f.auxiliary == ConLeche.Name.ofLeanName nm) with
          | some family => simp [familyFind, FindReading] at familySelection
          | none =>
            dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
            simp only [Aeneas.Std.bind_assoc] at h
            obtain ⟨⟨ctorRaw, ctorRest⟩, ctorCall, h⟩ := bind_eq_ok h
            have rawCtor := slice_find_spec
              inductive.Nested.restore.closure_2.Insts.CoreOpsFunctionFnMutTupleShared2Shared0TupleU32U32U32Bool
              key (fun p : U32 × U32 × U32 => decide (p.1 = key)) (fun _ => rfl) _ _ _ ctorCall
            simp only [List.drop_zero, alloc.vec.Vec.deref, Slice.from_val] at rawCtor
            have ctorSelection := model.constructor_find keyRead
            rw [← rawCtor] at ctorSelection
            cases ctorRaw with
            | none =>
              cases ctorFind : m.constructors.find? (fun c => c.auxiliary == ConLeche.Name.ofLeanName nm) with
              | some ctor => simp [ctorFind, FindReading] at ctorSelection
              | none =>
                dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                simp only [bne_iff_ne, ne_eq, not_true_eq_false, ↓reduceIte, bind_ok] at h
                try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                apply restore_structural_refines children ?_ model hw input
                  (by
                    unfold restoreStructural
                    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok]
                    convert h using 1)
                intro namedName levels equal
                have named := headEq.symm.trans equal
                cases named
                exact ⟨recFind, by simp [Restoration.template, familyFind, ctorFind]⟩
            | some raw =>
              cases ctorFind : m.constructors.find? (fun c => c.auxiliary == ConLeche.Name.ofLeanName nm) with
              | none => simp [ctorFind, FindReading] at ctorSelection
              | some ctor =>
                simp only [ctorFind, FindReading] at ctorSelection
                dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                simp only [Aeneas.Std.bind_assoc] at h
                obtain ⟨⟨baseRaw, baseRest⟩, baseCall, h⟩ := bind_eq_ok h
                have rawBase := slice_find_spec
                  inductive.Nested.restore.closure_3.Insts.CoreOpsFunctionFnMutTupleShared2Shared0PairU32U32Bool
                  raw.2.2 (fun p : U32 × U32 => decide (p.1 = raw.2.2)) (fun _ => rfl) _ _ _ baseCall
                simp only [List.drop_zero, alloc.vec.Vec.deref, Slice.from_val] at rawBase
                have baseSelection := model.family_find ctorSelection.2.2.2
                rw [← rawBase] at baseSelection
                cases baseRaw with
                | none =>
                  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                  simp only [core.option.Option.ok_or, bind_ok, Aeneas.Std.bind_assoc] at h
                  obtain ⟨_, _, h⟩ := bind_eq_ok h
                  simp at h
                | some rawFamily =>
                  cases baseFind : m.families.find? (fun f => f.auxiliary == ctor.family) with
                  | none => simp [baseFind, FindReading] at baseSelection
                  | some family =>
                    simp only [baseFind, FindReading] at baseSelection
                    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                    simp only [core.option.Option.ok_or, bind_ok, Aeneas.Std.bind_assoc] at h
                    obtain ⟨⟨baseHead, baseArgs⟩, baseSpine, h⟩ := bind_eq_ok h
                    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                    simp only [Aeneas.Std.bind_assoc] at h
                    obtain ⟨node, baseIndex, h⟩ := bind_eq_ok h
                    cases node with
                    | Const original baseUs =>
                      simp only [bind_ok, Aeneas.Std.bind_assoc] at h
                      obtain ⟨levelSlice, levelView, h⟩ := bind_eq_ok h
                      obtain ⟨⟨constant, terms0⟩, constantCall, h⟩ := bind_eq_ok h
                      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                      simp only [Aeneas.Std.bind_assoc] at h
                      obtain ⟨baseValues, baseView, h⟩ := bind_eq_ok h
                      obtain ⟨⟨templateBody, terms1⟩, application, h⟩ := bind_eq_ok h
                      have prepared : restoreConstructorTemplate before raw.2.1 rawFamily.2 = ok (templateBody, terms1) := by
                        unfold restoreConstructorTemplate
                        rw [baseSpine, bind_ok]
                        dsimp! (config := {zeta := true, iota := true, proj := true}) only
                        simp only [lift, bind_ok, baseIndex, Terms.clone_node]
                        rw [levelView, bind_ok, constantCall, bind_ok]
                        dsimp! (config := {zeta := true, iota := true, proj := true}) only
                        rw [baseView, bind_ok, application]
                      obtain ⟨inv0, growth0, bodyRead⟩ := restore_constructor_template_refines model.names hw
                        ctorSelection.2.2.1 baseSelection.2.2 prepared
                      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                      simp only [bind_ok, bne_iff_ne, Aeneas.Std.bind_assoc] at h
                      rw [ite_eq_left ctorSelection.1] at h
                      simp only [Aeneas.Std.bind_assoc] at h
                      obtain ⟨values, viewArgs, h⟩ := bind_eq_ok h
                      split at h
                      · simp only [Aeneas.Std.bind_assoc] at h
                        obtain ⟨_, _, h⟩ := bind_eq_ok h
                        try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                        simp at h
                      · next enough =>
                        simp only [Aeneas.Std.bind_assoc] at h
                        obtain ⟨⟨templateHandle, middle⟩, binding, h⟩ := bind_eq_ok h
                        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                        try simp only [Aeneas.Std.bind_assoc] at h
                        obtain ⟨initial, prefixCall, h⟩ := bind_eq_ok h
                        obtain ⟨iter, iterCall, h⟩ := bind_eq_ok h
                        obtain ⟨⟨verdict, final⟩, restoreCall, h⟩ := bind_eq_ok h
                        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                        simp only [bind_ok] at h
                        cases Result.ok_injective h
                        have continued : restoreAuxiliaryApplication nested {before with t := terms1}
                            handle head args key us raw.2.2 templateBody recmap = ok (.Ok result, after) := by
                          unfold restoreAuxiliaryApplication
                          rw [viewArgs, bind_ok, ite_eq_right enough, binding, bind_ok]
                          dsimp! (config := {zeta := true, iota := true, proj := true}) only
                          rw [prefixCall, bind_ok, iterCall, bind_ok, restoreCall, bind_ok]
                          rfl
                        obtain ⟨frame, invariant, growth, output, read, relation⟩ := restore_auxiliary_application_refines
                          (before := {before with t := terms1}) (levels := levels)
                          (fun child mem => children child (spine_argument_smaller mem))
                          (model.mono growth0) inv0 argsWF bodyRead
                          (argumentReads.imp (fun _ _ r => r.mono growth0)) recFind
                          (by simp [Restoration.template, familyFind, ctorFind, baseFind]) continued
                        refine ⟨?_, invariant, Terms.readingExtends_trans growth0 growth, output, read, ?_⟩
                        · simpa only using frame
                        · simpa only [← headEq, apps_spine] using relation
                    | _ => simp at h
    | some renamed =>
      cases mathFind : m.recursors.find? (fun p => p.1 == ConLeche.Name.ofLeanName nm) with
      | none => simp [mathFind, FindReading] at selected
      | some pair =>
        simp only [mathFind, FindReading] at selected
        have oldName : pair.1 = ConLeche.Name.ofLeanName nm := by simpa using List.find?_some mathFind
        have member := List.mem_of_find?_eq_some mathFind
        have member : (ConLeche.Name.ofLeanName nm, pair.2) ∈ m.recursors := by
          simpa only [← oldName, Prod.mk.eta] using member
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        simp only [Aeneas.Std.bind_assoc] at h
        obtain ⟨levelSlice, viewLevels, h⟩ := bind_eq_ok h
        obtain ⟨⟨newHead, terms⟩, constantCall, h⟩ := bind_eq_ok h
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        simp only [Aeneas.Std.bind_assoc] at h
        obtain ⟨values, viewArgs, h⟩ := bind_eq_ok h
        obtain ⟨⟨verdict, middle⟩, restoreCall, h⟩ := bind_eq_ok h
        cases verdict with
        | Err error => simp at h
        | Ok restoredArgs =>
          dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          simp only [Aeneas.Std.bind_assoc] at h
          obtain ⟨⟨final, terms'⟩, application, h⟩ := bind_eq_ok h
          dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          simp only [bind_ok] at h
          cases Result.ok_injective h
          have continued : restoreRecursorApplication nested before recmap renamed.2 us args =
              ok (.Ok result, {middle with t := terms'}) := by
            unfold restoreRecursorApplication
            rw [viewLevels, bind_ok, constantCall, bind_ok]
            dsimp! (config := {zeta := true, iota := true, proj := true}) only
            rw [viewArgs, bind_ok, restoreCall, bind_ok]
            dsimp! (config := {zeta := true, iota := true, proj := true}) only
            rw [application, bind_ok]
            rfl
          obtain ⟨frame, invariant, growth, output, read, relation⟩ := restore_recursor_application_refines
            (levels := levels) (fun child mem => children child (spine_argument_smaller mem)) model hw argsWF
            selected.2 member levelsRead argumentReads continued
          refine ⟨frame, invariant, growth, output, read, ?_⟩
          simpa only [← headEq, apps_spine] using relation
  | bound | free | sort | app | lam | pi | letE | proj | nat | str =>
    simp only [bind_ok] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases before
    apply restore_structural_refines children ?_ model hw input
      (by
        unfold restoreStructural
        simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok]
        convert h using 1
)
    intro n us equal
    rw [headEq] at equal
    contradiction

termination_by sizeOf expr
decreasing_by assumption

/-- Public binder restoration opens and recloses the saved global parameters around the proved recursive expression restoration. -/
theorem restore_binders_expression_spec {locals nested recmap before handle out after expr m}
    (model : RestorationReading before.t before.env locals nested recmap m)
    (invariant : Terms.StoreInvariant before.t before.env locals)
    (reading : ExprReads before.t before.env locals handle expr)
    (h : inductive.Nested.restore_binders nested before handle recmap = ok (.Ok out, after)) :
    after = {before with t := after.t, checks := after.checks} ∧
    Terms.StoreInvariant after.t before.env locals ∧
    ReadingExtends before.t after.t before.env before.env ∧
    ∃ result, ExprReads after.t before.env locals out result ∧ RestoresBinders m expr result :=
  restore_binders_refines (fun body => restore_body_refines body) model invariant reading h

end Kernel.Proof.Inductive
