import Proof.Inductive.RestoreRuleRefinement
import Proof.Terms.Structural

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Complete recursor readings during restoration retain the saved-local assignment as well as every declaration count and computation rule. -/
structure RestorationRecursorReading (terms : term.Terms) (environment : env.Environment)
    (locals : U32 → Option ConLeche.Expr) (raw : env.Decl) (recursor : Recursor) : Prop where
  nm : CNameReads environment raw.name recursor.signature.name
  params : List.Forall₂ (CNameReads environment) raw.params.val recursor.signature.levelParams
  type : ExprReads terms environment locals raw.ty recursor.signature.type
  kind : ∃ np ni nm minors rules parent,
    raw.kind = .Recursor np ni nm minors rules recursor.k parent ∧
    CNameReads environment parent recursor.parent ∧ np.val = recursor.nparams ∧
    ni.val = recursor.nindices ∧ nm.val = recursor.nmotives ∧ minors.val = recursor.nminors ∧
    List.Forall₂ (RestorationRuleReading terms environment locals) rules.val recursor.rules

/-- A closed installed recursor reads under the saved ambient assignment used for restoration. -/
theorem declaration_reading_restoration {terms environment locals raw recursor}
    (reading : DeclarationReading terms environment raw (.recursor recursor)) :
    RestorationRecursorReading terms environment locals raw recursor := by
  cases reading with
  | recursor signature kind parent np ni nm minors rules _ _ =>
    exact ⟨signature.nm, signature.params,
      exprReads_assignment_mono signature.type (by simp [noLocals]),
      _, _, _, _, _, _, kind, parent, np, ni, nm, minors,
      rules.imp (fun _ _ r => r.restoration)⟩

/-- Recursor-name lookup reads as its first matching mathematical renaming, including the unchanged fallback. -/
theorem restoration_recursor_name {terms environment locals nested recmap m handle nm}
    (model : RestorationReading terms environment locals nested recmap m)
    (reading : CNameReads environment handle nm) :
    CNameReads environment
      (((recmap.val.find? (fun p => decide (p.1 = handle))).map Prod.snd).getD handle)
      (((m.recursors.find? (fun p => p.1 == nm)).map Prod.snd).getD nm) := by
  have selected := model.recursor_find reading
  cases raw : recmap.val.find? (fun p => decide (p.1 = handle)) <;>
    cases math : m.recursors.find? (fun p => p.1 == nm) <;>
    simp only [raw, math, FindReading] at selected ⊢
  · exact reading
  · exact selected.2

/-- The generated parent-restoration closure reads the original container name at the head of its saved family body. -/
theorem restoration_parent_head {terms environment locals template pair out} {family : NestedFamily}
    (body : ExprReads terms environment locals template family.body)
    (storage : ArenaWF terms.scope.nodes)
    (pairBody : pair.2 = template)
    (h : inductive.Nested.restore_recursor.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared0PairU32U32U32.call_once
      terms pair = ok out) : CNameReads environment out family.original := by
  unfold inductive.Nested.restore_recursor.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared0PairU32U32U32.call_once at h
  rcases pair with ⟨key, template'⟩
  dsimp only at pairBody h
  subst template'
  obtain ⟨⟨head, count⟩, headCall, h⟩ := bind_eq_ok h
  have headRead := (Terms.head_arity_spec storage body headCall).1
  simp only [NestedFamily.body, apps_head, ConLeche.Expr.getAppFn] at headRead
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
  obtain ⟨node, indexed, h⟩ := bind_eq_ok h
  have stored : (arenaData terms.scope.nodes)[head.val]? = some node := by
    simpa using Terms.node_index indexed storage
  generalize headEq : ConLeche.Expr.const family.original family.levels = expr at headRead
  obtain ⟨actual, entry, shape⟩ := Terms.exprReads_node headRead
  cases Option.some.inj (entry.symm.trans stored)
  cases shape with
  | const nameRead levelsRead =>
    cases Result.ok_injective h
    have nameEq := (ConLeche.Expr.const.inj headEq).1
    exact ⟨_, nameRead, nameEq⟩
  | _ => cases headEq

/-- Successful restoration of one recursor implements its complete mathematical type, constructor, rule-body, parent and name substitutions while preserving parser framing, all counts, the K-like flag and the full term-store invariant. -/
theorem restore_recursor_refines {locals nested recmap m before after raw out recursor}
    (model : RestorationReading before.t before.env locals nested recmap m)
    (hw : Terms.StoreInvariant before.t before.env locals)
    (input : RestorationRecursorReading before.t before.env locals raw recursor)
    (h : inductive.Nested.restore_recursor nested before raw recmap = ok (.Ok out, after)) :
    after = {before with t := after.t, checks := after.checks} ∧
    Terms.StoreInvariant after.t before.env locals ∧
    ReadingExtends before.t after.t before.env before.env ∧
    out.unsafe_ = false ∧ out.partial = false ∧
    ∃ restored, RestorationRecursorReading after.t before.env locals out restored ∧
      RestoredRecursor m recursor restored := by
  obtain ⟨np, ni, nm, minors, rules, parent, kind, parentRead, hnp, hni, hnm, hminors, ruleReads⟩ := input.kind
  unfold inductive.Nested.restore_recursor at h
  simp only [core.slice.Slice.iter, bind_ok] at h
  obtain ⟨⟨found, restIter⟩, nameSearch, h⟩ := bind_eq_ok h
  have rawNameFind := slice_find_spec
    inductive.Nested.restore_recursor.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0PairU32U32Bool
    raw.name (fun p : U32 × U32 => decide (p.1 = raw.name)) (fun _ => rfl) _ _ _ nameSearch
  simp only [List.drop_zero] at rawNameFind
  obtain ⟨renamed, renameCall, h⟩ := bind_eq_ok h
  have renameEq : renamed = (((recmap.val.find? (fun p => decide (p.1 = raw.name))).map Prod.snd).getD raw.name) := by
    rw [← rawNameFind]
    cases found <;> simpa [core.option.Option.map_or,
      inductive.Nested.restore_recursor.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0PairU32U32U32.call_once]
      using (Result.ok_injective renameCall).symm
  obtain ⟨⟨verdict, typed⟩, restoreType, h⟩ := bind_eq_ok h
  cases verdict with
  | Err error => simp at h
  | Ok typeHandle =>
    obtain ⟨typeFrame, typeInv, typeGrowth, restoredType, typeRead, typeRestored⟩ :=
      restore_binders_expression_spec model hw input.type restoreType
    have typedEnv : typed.env = before.env := by rw [typeFrame]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    simp only [kind, alloc.vec.IntoIteratorVec.into_iter] at h
    obtain ⟨iter, iteration, h⟩ := bind_eq_ok h
    cases Result.ok_injective iteration
    obtain ⟨loopResult, restoreRules, h⟩ := bind_eq_ok h
    cases loopResult with
    | inr error =>
      cases Result.ok_injective h
      exact (restore_recursor_rules_error recmap nested _ _ _ _ _ restoreRules _ rfl).elim
    | inl result =>
      rcases result with ⟨nested', final, newrules⟩
      obtain ⟨nestedEq, ruleFrame, ruleInv, ruleGrowth, restoredRules, relations, restoredReadings⟩ :=
        restore_recursor_rules_refines locals nested recmap m rules typed _ nested' final newrules recursor.rules []
          (by simpa only [typedEnv] using model.mono typeGrowth)
          (by simpa only [typedEnv] using typeInv)
          (by simpa only [typedEnv] using ruleReads.imp (fun _ _ r => r.mono typeGrowth))
          (by simp [alloc.vec.Vec.new]) restoreRules
      subst nested'
      have finalEnv : final.env = before.env := by rw [ruleFrame, typedEnv]
      have ruleGrowth : ReadingExtends typed.t final.t before.env before.env := by simpa only [typedEnv] using ruleGrowth
      have growth := Terms.readingExtends_trans typeGrowth ruleGrowth
      simp only [core.slice.Slice.iter, bind_ok] at h
      obtain ⟨⟨family, familyRest⟩, parentSearch, h⟩ := bind_eq_ok h
      have rawFamilyFind := slice_find_spec
        inductive.Nested.restore_recursor.closure_4.Insts.CoreOpsFunctionFnMutTupleShared2Shared0PairU32U32Bool
        parent (fun p : U32 × U32 => decide (p.1 = parent)) (fun _ => rfl) _ _ _ parentSearch
      simp only [List.drop_zero, alloc.vec.Vec.deref, Slice.from_val] at rawFamilyFind
      obtain ⟨restoredParent, parentCall, h⟩ := bind_eq_ok h
      have restoredParentRead : CNameReads before.env restoredParent
          (((m.families.find? (fun f => f.auxiliary == recursor.parent)).map NestedFamily.original).getD recursor.parent) := by
        have selected := model.family_find parentRead
        rw [← rawFamilyFind] at selected
        cases family with
        | none =>
          cases math : m.families.find? (fun f => f.auxiliary == recursor.parent) with
          | some entry => simp [math, FindReading] at selected
          | none =>
            simp only [core.option.Option.map_or] at parentCall
            cases Result.ok_injective parentCall
            simpa [math] using parentRead
        | some pair =>
          cases math : m.families.find? (fun f => f.auxiliary == recursor.parent) with
          | none => simp [math, FindReading] at selected
          | some entry =>
            simp only [math, FindReading] at selected
            simp only [core.option.Option.map_or] at parentCall
            have read := restoration_parent_head (selected.2.2.mono growth) ruleInv.terms.nodes rfl parentCall
            simpa [math] using read
      cases Result.ok_injective h
      let restored : Recursor := {
        signature := ⟨((m.recursors.find? (fun p => p.1 == recursor.signature.name)).map Prod.snd).getD
          recursor.signature.name, recursor.signature.levelParams, restoredType⟩
        nparams := recursor.nparams, nindices := recursor.nindices, nmotives := recursor.nmotives,
        nminors := recursor.nminors, rules := restoredRules, k := recursor.k, parent :=
          ((m.families.find? (fun f => f.auxiliary == recursor.parent)).map NestedFamily.original).getD recursor.parent }
      refine ⟨?_, ?_, growth, rfl, rfl, restored, ?_, ?_⟩
      · rw [ruleFrame, typeFrame]
      · simpa only [typedEnv] using ruleInv
      · refine ⟨?_, input.params, typeRead.mono ruleGrowth, np, ni, nm, minors, newrules,
          restoredParent, rfl, restoredParentRead, hnp, hni, hnm, hminors, ?_⟩
        · rw [renameEq]
          exact restoration_recursor_name model input.nm
        · simpa only [typedEnv, List.nil_append] using restoredReadings
      · exact ⟨rfl, rfl, typeRestored, rfl, rfl, rfl, rfl, rfl, rfl, relations⟩

end Kernel.Proof.Inductive
