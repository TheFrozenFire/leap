import Proof.Inductive.SuppliedUniverseGuard
import Proof.Inductive.SuppliedCheckingFrame
import Proof.Inductive.SuppliedChecking
import Proof.Inductive.SuppliedFlags
import Proof.Inductive.SuppliedInstantiation
import Proof.Inductive.ParameterLevels
import Proof.Inductive.IteratorQuantifiers

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxRecDepth 10000
set_option synthInstance.maxSize 2147483648
set_option maxHeartbeats 2000000

/-- Supplied bodies are instantiated at the generated declaration's universe parameters. Every skipped check has mathematical structural-equality evidence, and every other type or rule body follows the full inference and positive conversion sequence. -/
def SuppliedBodyComparison (before after : parse.Input) (params : alloc.vec.Vec U32)
    (type : U32) (rules : alloc.vec.Vec env.Rule) (expected : env.Decl)
    (expectedRules : alloc.vec.Vec env.Rule) : Prop :=
  ∃ levels levelTerms renamedTerms prepared actualType rhss, ∃ (flags : alloc.vec.Vec Bool) (tySame : Bool),
    term.Terms.param_levels before.t expected.params.deref = ok (levels, levelTerms) ∧
    term.Terms.instantiate_levels levelTerms type params.deref levels.deref = ok (actualType, renamedTerms) ∧
    inductive.verify_rec_loop0_loop0 {slice := rules.slice, i := 0}
      {before with t := renamedTerms} params levels (alloc.vec.Vec.new U32) = ok (prepared, rhss) ∧
    (ArenaWF prepared.t.scope.nodes →
      (tySame = true → SameTerms prepared.t prepared.env noLocals actualType expected.ty) ∧
      flags.val.length = rhss.val.length ∧
      RuleFlagsSound prepared.t prepared.env noLocals rhss.val expectedRules.val flags.val) ∧
    ((tySame = true ∧ flags.val.all id = true ∧ after = prepared) ∨
      ∃ checker checked,
        check.Checker.new prepared.t prepared.env prepared.checks expected.params = ok checker ∧
        SuppliedRecursorChecks tySame actualType expected
          ((rhss.val.zip expectedRules.val).zip flags.val) checker checked ∧
        after = {prepared with t := checked.en.t, checks := checked.en.s})

/-- The supplied-recursor comparison loop establishes the complete body-comparison protocol after its rule metadata guards. The structural fast paths are justified by the shared comparison memo, including every positive rule flag. -/
theorem verify_rec_loop0_comparison :
    ∀ iter input i v i1 ap ai am an ar ak i2 b b1 v1 i3 v2 i4 ep ei em en er ek i5 b2 b3 s s1 out,
      inductive.verify_rec_loop0 iter input i v i1 ap ai am an ar ak i2 b b1 v1
        i3 v2 i4 ep ei em en er ek i5 b2 b3 s s1 = ok out →
      out.elim Prod.fst Prod.fst = .Ok () →
      SuppliedBodyComparison input (out.elim Prod.snd Prod.snd) v i1 ar
        ⟨i3, v2, i4, .Recursor ep ei em en er ek i5, b2, b3⟩ er := by
  partial_induct inductive.verify_rec_loop0
  intro rec ih iter input i v i1 ap ai am an ar ak i2 b b1 v1 i3 v2 i4 ep ei em en er ek i5 b2 b3 s s1 out h success
  dsimp only at h
  obtain ⟨⟨item, next⟩, _, h⟩ := bind_eq_ok h
  cases item with
  | some pair =>
    rcases pair with ⟨actual, expected⟩
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    split at h
    · simp only [bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      cases success
    · split at h
      · simp only [bind_ok] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        cases success
      · simp only [bind_ok] at h
        exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h success
  | none =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨⟨levels, levelTerms⟩, hl, h⟩ := bind_eq_ok h
    obtain ⟨⟨actualType, renamedTerms⟩, ht, h⟩ := bind_eq_ok h
    obtain ⟨iterator, hi, h⟩ := bind_eq_ok h
    have iteratorEq : iterator = {slice := ar.slice, i := 0} := by cases Result.ok_injective hi; rfl
    subst iterator
    obtain ⟨⟨prepared, rhss⟩, hr, h⟩ := bind_eq_ok h
    obtain ⟨seen, initial, h⟩ := bind_eq_ok h
    obtain ⟨⟨sameType, seen'⟩, typeComparison, h⟩ := bind_eq_ok h
    obtain ⟨flags, flagComparison, h⟩ := bind_eq_ok h
    have comparison : ArenaWF prepared.t.scope.nodes →
        (sameType = true → SameTerms prepared.t prepared.env noLocals actualType
          ({name := i3, params := v2, ty := i4, kind := .Recursor ep ei em en er ek i5,
            unsafe_ := b2, partial := b3, identity := none} : env.Decl).ty) ∧
        flags.val.length = rhss.val.length ∧
        RuleFlagsSound prepared.t prepared.env noLocals rhss.val er.val flags.val := by
      intro storage
      have memo := same_term_spec prepared.t prepared.env noLocals storage _ _ _ _ _
        (term_pairs_default_sound initial) typeComparison
      obtain ⟨flagCount, flagsSound⟩ := supplied_rule_flags prepared.env noLocals prepared storage er rhss
        _ _ _ _ (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
        (by simp [alloc.vec.Vec.len]) (by scalar_tac) memo.1
        (by intro index rhs rule positive; simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at positive)
        flagComparison
      exact ⟨memo.2, flagCount, flagsSound⟩
    obtain ⟨branch, hb, h⟩ := bind_eq_ok h
    refine ⟨levels, levelTerms, renamedTerms, prepared, actualType, rhss, flags, sameType,
      hl, ht, hr, comparison, ?_⟩
    cases branch with
    | inr result =>
      cases sameType with
      | false => simp at hb
      | true =>
        obtain ⟨iterator, iteratorRead, hb⟩ := bind_eq_ok hb
        obtain ⟨⟨all, rest⟩, allCheck, hb⟩ := bind_eq_ok hb
        cases all with
        | false => simp at hb
        | true =>
          cases Result.ok_injective hb
          cases Result.ok_injective h
          have eq := slice_all_spec
            inductive.verify_rec.closure_2.Insts.CoreOpsFunctionFnMutTupleShared0BoolBool
            () id (fun _ => rfl) _ _ _ allCheck
          cases Result.ok_injective iteratorRead
          exact .inl ⟨rfl, by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using eq.symm, rfl⟩
    | inl ignored =>
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      obtain ⟨⟨terms, replacement⟩, hterms, h⟩ := bind_eq_ok h
      have eq : terms = prepared.t := mem_take_original hterms
      subst terms
      obtain ⟨⟨store, replacement⟩, hstore, h⟩ := bind_eq_ok h
      have eq : store = prepared.checks := mem_take_original hstore
      subst store
      obtain ⟨params, hparams, h⟩ := bind_eq_ok h
      have eq := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) hparams
      subst params
      obtain ⟨checker, created, h⟩ := bind_eq_ok h
      obtain ⟨⟨result, checked⟩, checking, h⟩ := bind_eq_ok h
      simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at h
      cases Result.ok_injective h
      cases success
      exact .inr ⟨checker, checked, created, by
        simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using check_supplied_recursor_spec checking, rfl⟩

/-- The body-comparison protocol uses the computation-rule vectors of the actual and expected recursor kinds. -/
def SuppliedBodyAgreement (before after : parse.Input) (actual : inductive.Rec) (expected : env.Decl) : Prop :=
  match actual.d.kind, expected.kind with
  | .Recursor _ _ _ _ rules _ _, .Recursor _ _ _ _ expectedRules _ _ =>
    SuppliedBodyComparison before after actual.d.params actual.d.ty rules expected expectedRules
  | _, _ => False

/-- Success of public supplied-recursor verification identifies the first matching generated declaration and establishes both its complete metadata agreement and the body-comparison protocol. -/
theorem verify_rec_comparison {input after actual generated names}
    (h : inductive.verify_rec input actual generated names = ok (.Ok (), after)) :
    ∃ expected ∈ generated.val,
      generated.val.find? (fun d => decide (d.name = actual.d.name)) = some expected ∧
      SuppliedMetadataAgrees actual expected names.val ∧
      SuppliedBodyAgreement input after actual expected := by
  have accepted := h
  unfold inductive.verify_rec at h
  obtain ⟨different, _, h⟩ := bind_eq_ok h
  cases different with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      simp at h
    · simp only [core.slice.Slice.iter, bind_ok] at h
      obtain ⟨⟨found, rest⟩, search, h⟩ := bind_eq_ok h
      have foundEq := slice_find_spec
        inductive.verify_rec.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0DeclBool
        actual (fun d : env.Decl => decide (d.name = actual.d.name)) (fun _ => rfl) _ _ _ search
      simp only [List.drop_zero] at foundEq
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      cases found with
      | none =>
        simp only [core.option.Option.ok_or, bind_ok] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        simp at h
      | some expected =>
        simp only [core.option.Option.ok_or, bind_ok] at h
        split at h
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          simp at h
        · cases actualKind : actual.d.kind <;> simp only [actualKind] at h <;> try {simp at h}
          case Recursor ap ai am an ar ak parent =>
            obtain ⟨different, _, h⟩ := bind_eq_ok h
            obtain ⟨guarded, guardCall, h⟩ := bind_eq_ok h
            have guardCall : suppliedUniverseGuard input actual ar different = ok guarded := by
              simpa only [suppliedUniverseGuard, core.slice.Slice.iter, bind_ok, core.convert.IntoFrom.into] using guardCall
            have preserved := suppliedUniverseGuard_frame (input := input) (actual := actual) (rules := ar)
              (different := different) guardCall
            rcases preserved with same | ⟨error, rejected⟩
            · subst guarded
              dsimp! only at h
              cases expectedKind : expected.kind <;> simp only [expectedKind] at h <;> try {simp at h}
              case Recursor ep ei em en er ek expectedParent =>
                obtain ⟨different, _, h⟩ := bind_eq_ok h
                cases different with
                | true =>
                  simp only [↓reduceIte] at h
                  obtain ⟨_, _, h⟩ := bind_eq_ok h
                  simp at h
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  split at h
                  · obtain ⟨_, _, h⟩ := bind_eq_ok h
                    simp at h
                  · simp only [core.slice.Slice.iter,
                      core.iter.traits.iterator.Iterator.zip.trait_default,
                      core.iter.traits.iterator.Iterator.zip.default,
                      SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
                      bind_ok] at h
                    obtain ⟨out, loop, h⟩ := bind_eq_ok h
                    have success : out.elim Prod.fst Prod.fst = .Ok () := by
                      cases out <;> cases Result.ok_injective h <;> rfl
                    have comparison := verify_rec_loop0_comparison _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ loop success
                    obtain ⟨matched, member, find, metadata⟩ := verify_rec_metadata accepted
                    have eq : matched = expected := Option.some.inj (find.symm.trans foundEq.symm)
                    subst matched
                    refine ⟨expected, member, find, metadata, ?_⟩
                    have expectedRecord : {expected with kind := .Recursor ep ei em en er ek expectedParent} = expected := by
                      rw [← expectedKind]
                    change SuppliedBodyComparison input (out.elim Prod.snd Prod.snd) actual.d.params actual.d.ty ar
                      {expected with kind := .Recursor ep ei em en er ek expectedParent} er at comparison
                    rw [expectedRecord] at comparison
                    cases out <;> cases Result.ok_injective h <;>
                      simpa [SuppliedBodyAgreement, actualKind, expectedKind] using comparison

            · subst guarded
              simp at h
/-- A structurally equal target inherits an instantiated source expression's reading at every universe valuation. -/
theorem SameTerms.evalReads {t environment locals a b expr}
    (same : SameTerms t environment locals a b)
    (read : Terms.EvalExprReads t environment locals a expr) :
    Terms.EvalExprReads t environment locals b expr := by
  obtain ⟨source, reading, agreement⟩ := read
  exact ⟨source, same source reading, agreement⟩

/-- The body-comparison preparation produces the mathematical universe instances of the original signature and every original rule. Every structural fast path therefore identifies the generated body with that universe instance, including when level storage normalizes the representation. -/
theorem SuppliedBodyComparison.instantiated {before after params type rules expected expectedRules keys generatedKeys expr bodies}
    (comparison : SuppliedBodyComparison before after params type rules expected expectedRules)
    (hi : Levels.NamesInjective before.env.name_keys)
    (hw : Terms.StoreInvariant before.t before.env noLocals)
    (paramsRead : Levels.ParamsRead before.env.name_keys params.val keys)
    (generatedParamsRead : Levels.ParamsRead before.env.name_keys expected.params.val generatedKeys)
    (typeRead : ExprReads before.t before.env noLocals type expr) (closed : expr.hasFvar = false)
    (ruleReads : List.Forall₂ (fun rule body => ExprReads before.t before.env noLocals rule.rhs body ∧ body.hasFvar = false)
      rules.val bodies) :
    ∃ (prepared : parse.Input) (actualType : U32) (rhss : alloc.vec.Vec U32) (flags : alloc.vec.Vec Bool) (tySame : Bool),
      Terms.StoreInvariant prepared.t before.env noLocals ∧
      ReadingExtends before.t prepared.t before.env before.env ∧
      Terms.EvalExprReads prepared.t before.env noLocals actualType
        (expr.instantiateLevelParams keys (generatedKeys.map .param)) ∧
      List.Forall₂ (Terms.EvalExprReads prepared.t before.env noLocals) rhss.val
        (bodies.map (fun body => body.instantiateLevelParams keys (generatedKeys.map .param))) ∧
      (tySame = true → Terms.EvalExprReads prepared.t before.env noLocals expected.ty
        (expr.instantiateLevelParams keys (generatedKeys.map .param))) ∧
      flags.val.length = rhss.val.length ∧
      RuleFlagsSound prepared.t before.env noLocals rhss.val expectedRules.val flags.val := by
  obtain ⟨levels, levelTerms, renamedTerms, prepared, actualType, rhss, flags, tySame,
    levelCall, typeCall, rulesCall, comparisons, protocol⟩ := comparison
  obtain ⟨invariant1, growth1, levelsRead⟩ := parameter_levels_spec hw
    (by simpa [alloc.vec.Vec.deref] using generatedParamsRead) levelCall
  obtain ⟨_, growth2, _, read2⟩ := Terms.instantiate_levels_of_memo (ks := keys) (vs := generatedKeys.map .param) hi invariant1.terms invariant1.instances
    (typeRead.mono growth1) closed (by simpa [alloc.vec.Vec.deref] using paramsRead)
    (by simpa [alloc.vec.Vec.deref] using levelsRead) typeCall
  have invariant2 := invariant1.instantiate_levels (ks := keys) (vs := generatedKeys.map .param) hi (typeRead.mono growth1) closed
    (by simpa [alloc.vec.Vec.deref] using paramsRead)
    (by simpa [alloc.vec.Vec.deref] using levelsRead) typeCall
  have both := Terms.readingExtends_trans growth1 growth2
  obtain ⟨frame, growth3, invariant3, read3⟩ := supplied_rules_instantiate params levels
    _ {before with t := renamedTerms} _ _ _ noLocals keys (generatedKeys.map .param) bodies []
    hi invariant2 paramsRead (levelsRead.imp fun _ _ h => h.mono (.refl _) growth2.levels)
    (by simpa [alloc.vec.Vec.val] using ruleReads.imp (fun _ _ h => ⟨h.1.mono both, h.2⟩))
    .nil rulesCall
  have environment := congrArg parse.Input.env frame
  change prepared.env = before.env at environment
  obtain ⟨same, count, sound⟩ := comparisons invariant3.terms.nodes
  refine ⟨prepared, actualType, rhss, flags, tySame, invariant3,
    Terms.readingExtends_trans both growth3, read2.mono growth3, ?_, ?_, count, ?_⟩
  · simpa using read3
  · intro positive
    have equality : SameTerms prepared.t before.env noLocals actualType expected.ty := by
      simpa only [environment] using same positive
    exact equality.evalReads (read2.mono growth3)
  · simpa only [environment] using sound

end Kernel.Proof.Inductive
