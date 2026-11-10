import Proof.Inductive.SuppliedSignatureMetadata
import Proof.Inductive.ParameterSupport
import Proof.Inductive.SuppliedRuleCertificates

open Aeneas Aeneas.Std Result WP Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

private theorem parameter_names_eq {left right : alloc.vec.Vec U32}
    (run : alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 left right = ok false) :
    left.val = right.val := by
  have spec := core.slice.cmp.PartialEqSlice.ne_homo_spec core.cmp.PartialEqU32 left.slice right.slice
    (by intro x y; simp [core.cmp.impls.PartialEqU32.ne, spec_ok])
  have call : core.slice.cmp.PartialEqSlice.ne core.cmp.PartialEqU32 left.slice right.slice = ok false := by
    simpa [core.slice.cmp.PartialEqSlice.ne, alloc.vec.partial_eq.PartialEqVec.ne,
      alloc.vec.Vec.length, Slice.length, alloc.vec.Vec.val] using run
  rw [call] at spec
  have same : left.slice = right.slice := by
    simpa only [spec_ok, Bool.false_eq_true, false_iff, not_not] using spec
  exact congrArg Slice.val same

/-- Successful supplied verification retains equal parameter names or the exact hygiene calls on the supplied type and every supplied rule. -/
theorem verify_rec_universe_checks {input after actual generated names}
    (h : inductive.verify_rec input actual generated names = ok (.Ok (), after)) :
    ∃ expected ∈ generated.val,
      generated.val.find? (fun d => decide (d.name = actual.d.name)) = some expected ∧
      (actual.d.params.val = expected.params.val ∨
        inductive.params_within input.t actual.d.ty actual.d.params.deref = ok true ∧
        ∀ np ni nm minors rules k parent,
          actual.d.kind = .Recursor np ni nm minors rules k parent →
          ∀ rule ∈ rules.val,
            inductive.params_within input.t rule.rhs actual.d.params.deref = ok true) := by
  unfold inductive.verify_rec at h
  obtain ⟨different, hgroup, h⟩ := bind_eq_ok h
  cases different with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  | false =>
    have group := recursor_group_eq hgroup
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases safe : actual.d.unsafe_ with
    | true =>
      simp only [safe, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
    | false =>
      simp only [safe, Bool.false_eq_true, ↓reduceIte, core.slice.Slice.iter, bind_ok] at h
      obtain ⟨⟨found, rest⟩, hf, h⟩ := bind_eq_ok h
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      have foundEq := slice_find_spec
        inductive.verify_rec.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0DeclBool
        actual (fun d : env.Decl => decide (d.name = actual.d.name)) (fun _ => rfl) _ _ _ hf
      simp only [List.drop_zero] at foundEq
      cases found with
      | none =>
        simp only [core.option.Option.ok_or, bind_ok] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        simp at h
      | some expected =>
        have member := List.mem_of_find?_eq_some foundEq.symm
        have nameEq : expected.name = actual.d.name := by
          simpa using List.find?_some foundEq.symm
        simp only [core.option.Option.ok_or, bind_ok] at h
        by_cases arity : actual.d.params.val.length = expected.params.val.length
        · simp [arity] at h
          cases actualKind : actual.d.kind <;> simp only [actualKind] at h <;> try {simp at h}
          case Recursor ap ai am an ar ak parent =>
            obtain ⟨different, parameterComparison, h⟩ := bind_eq_ok h
            obtain ⟨guarded, guardCall, h⟩ := bind_eq_ok h
            have guardCall : suppliedUniverseGuard input actual ar different = ok guarded := by
              simpa only [suppliedUniverseGuard, core.slice.Slice.iter, bind_ok, core.convert.IntoFrom.into] using guardCall
            have preserved := suppliedUniverseGuard_frame guardCall
            rcases preserved with same | ⟨error, rejected⟩
            · subst guarded
              refine ⟨expected, member, foundEq.symm, ?_⟩
              cases different with
              | false => exact .inl (parameter_names_eq parameterComparison)
              | true =>
                have checks := suppliedUniverseGuard_checks guardCall
                refine .inr ⟨checks.2.1, ?_⟩
                intro np ni nm minors rules k recParent kind rule included
                cases kind
                exact checks.2.2 rule included
            · subst guarded
              simp at h
        · simp [arity] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          simp at h

/-- The passing supplied-type guard provides precisely the hygiene field retained by a source-body certificate. Equal parameter handles retain equal structural names. -/
theorem supplied_type_hygiene {input : parse.Input} {actual : inductive.Rec} {expected : env.Decl}
    {assignment parameters sourceParameters expression}
    (checks : actual.d.params.val = expected.params.val ∨
      inductive.params_within input.t actual.d.ty actual.d.params.deref = ok true)
    (invariant : Terms.TermsWF input.t input.env assignment)
    (params : Levels.ParamsRead input.env.name_keys actual.d.params.val parameters)
    (sourceParams : Levels.ParamsRead input.env.name_keys expected.params.val sourceParameters)
    (reading : ExprReads input.t input.env noLocals actual.d.ty expression) :
    parameters = sourceParameters ∨ Terms.UniverseSupported parameters expression := by
  rcases checks with same | checked
  · left
    rw [same] at params
    exact forall₂_functional (r := CNameReads input.env) CNameReads.functional params sourceParams
  · right
    exact params_within_support (ps := actual.d.params.deref) invariant
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using params) reading checked

/-- Accepted supplied verification issues the type's source hygiene under the installed and generated formal parameters. -/
theorem verify_rec_type_hygiene {input after actual generated names expected assignment parameters sourceParameters expression}
    (accepted : inductive.verify_rec input actual generated names = ok (.Ok (), after))
    (found : generated.val.find? (fun d => decide (d.name = actual.d.name)) = some expected)
    (invariant : Terms.TermsWF input.t input.env assignment)
    (params : Levels.ParamsRead input.env.name_keys actual.d.params.val parameters)
    (sourceParams : Levels.ParamsRead input.env.name_keys expected.params.val sourceParameters)
    (reading : ExprReads input.t input.env noLocals actual.d.ty expression) :
    parameters = sourceParameters ∨ Terms.UniverseSupported parameters expression := by
  obtain ⟨matched, _, found', checks⟩ := verify_rec_universe_checks accepted
  have same := Option.some.inj (found'.symm.trans found)
  subst matched
  exact supplied_type_hygiene (checks.imp id And.left) invariant params sourceParams reading

/-- Every supplied RHS receives the same hygiene evidence from its record's accepted verification. -/
theorem verify_rec_rule_hygiene {input after actual generated names expected assignment parameters sourceParameters
      np ni nm minors rules k parent rule expression}
    (accepted : inductive.verify_rec input actual generated names = ok (.Ok (), after))
    (found : generated.val.find? (fun d => decide (d.name = actual.d.name)) = some expected)
    (kind : actual.d.kind = .Recursor np ni nm minors rules k parent) (member : rule ∈ rules.val)
    (invariant : Terms.TermsWF input.t input.env assignment)
    (params : Levels.ParamsRead input.env.name_keys actual.d.params.val parameters)
    (sourceParams : Levels.ParamsRead input.env.name_keys expected.params.val sourceParameters)
    (reading : ExprReads input.t input.env noLocals rule.rhs expression) :
    parameters = sourceParameters ∨ Terms.UniverseSupported parameters expression := by
  obtain ⟨matched, _, found', checks⟩ := verify_rec_universe_checks accepted
  have same := Option.some.inj (found'.symm.trans found)
  subst matched
  rcases checks with same | checks
  · left
    rw [same] at params
    exact forall₂_functional (r := CNameReads input.env) CNameReads.functional params sourceParams
  · exact .inr (params_within_support (ps := actual.d.params.deref) invariant
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using params) reading
      (checks.2 _ _ _ _ _ _ _ kind rule member))

/-- A supplied type or RHS receives its source-body certificate from the successful hygiene guard and the actual positional universe instantiation. The checking world's parameter names may differ from the installed declaration's names. -/
theorem sourceBody_of_supplied_instantiation
    {target source : Nbe.World} {initial : term.Terms} {raw representative : U32}
    {parameters sourceParameters : List ConLeche.Name} {params originalParams levels : Slice U32}
    {expression : ConLeche.Expr} {assignment : U32 → Option ConLeche.Expr}
    (names : Levels.NamesInjective source.environment.name_keys)
    (invariant : Terms.StoreInvariant initial source.environment assignment)
    (rawRead : ExprReads initial source.environment noLocals raw expression)
    (installed : ExprReads target.terms target.environment noLocals raw expression)
    (paramsRead : Levels.ParamsRead source.environment.name_keys params.val parameters)
    (originalRead : Levels.ParamsRead source.environment.name_keys originalParams.val sourceParameters)
    (levelsRead : List.Forall₂ (LevelReads source.environment.name_keys initial.u.levels)
      levels.val (sourceParameters.map ConLeche.Level.param))
    (arity : parameters.length = sourceParameters.length)
    (guard : params.val = originalParams.val ∨ inductive.params_within initial raw params = ok true)
    (call : term.Terms.instantiate_levels initial raw params levels = ok (representative, source.terms)) :
    Nbe.SourceBody target parameters raw source sourceParameters representative := by
  have hygiene : parameters = sourceParameters ∨ Terms.UniverseSupported parameters expression := by
    rcases guard with same | checked
    · left
      rw [same] at paramsRead
      exact forall₂_functional (r := CNameReads source.environment) CNameReads.functional paramsRead originalRead
    · exact .inr (params_within_support invariant.terms paramsRead rawRead checked)
  exact sourceBody_of_instantiate_levels names invariant rawRead installed paramsRead levelsRead arity hygiene call

end Kernel.Proof.Inductive
