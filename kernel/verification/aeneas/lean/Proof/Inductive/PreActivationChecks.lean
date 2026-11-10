import Proof.Inductive.ComputationPhase
import Proof.Inductive.RuleChecking
import Proof.Terms.EvalConstruction

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

/-- Successful computation-rule calls in their actual execution order, with each call consuming the preceding checker's store and syntax. -/
inductive RuleCheckSequence (application : inductive.RecursorApp) :
    check.Checker → List env.Rule → check.Checker → Prop
  | nil {checker} : RuleCheckSequence application checker [] checker
  | cons {before middle after rule rules} :
      inductive.RecursorApp.check_rule application before rule = ok (.Ok (), middle) →
      RuleCheckSequence application middle rules after →
      RuleCheckSequence application before (rule :: rules) after

/-- Each proposed rule retains its actual application construction, both full inference calls and the accepted type comparison. -/
theorem RuleCheckSequence.calls {application before after rules}
    (sequence : RuleCheckSequence application before rules after) :
    ∀ rule ∈ rules, ∃ start finish,
      inductive.RecursorApp.check_rule application start rule = ok (.Ok (), finish) ∧
      Nonempty (RuleCheckCalls application start rule finish) := by
  induction sequence with
  | nil => simp
  | @cons before middle after rule rules call tail ih =>
    intro selected member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨before, middle, call, check_rule_applications_checked call⟩
    · exact ih selected member

private theorem recursor_rule_loop_sequence (application : inductive.RecursorApp) :
    ∀ iter before out,
      inductive.recursor_rules_preserve_types_loop iter before application = ok out →
      ∀ after, (out = .inl after ∨ out = .inr (.Ok (), after)) →
        RuleCheckSequence application before (iter.slice.val.drop iter.i) after := by
  partial_induct inductive.recursor_rules_preserve_types_loop
  intro rec ih iter before out run after success
  dsimp only at run
  obtain ⟨⟨item, next⟩, step, run⟩ := bind_eq_ok run
  have remaining := slice_next_remaining env.Rule _ _ _ step
  dsimp only [NextRemaining] at remaining
  cases item with
  | none =>
    cases Result.ok_injective run
    rcases success with equal | equal
    · cases equal
      rw [remaining]
      exact .nil
    · cases equal
  | some rule =>
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
    obtain ⟨⟨verdict, middle⟩, checked, run⟩ := bind_eq_ok run
    cases verdict with
    | Err error =>
      cases Result.ok_injective run
      rcases success with equal | equal <;> cases equal
    | Ok result =>
      cases result
      rw [remaining]
      exact .cons checked (ih _ _ _ run after success)

/-- The signature's actual full sort check and all successful proposed-rule checks before installation. The proposed declaration can carry rules while the active recursor has an empty rule list. -/
structure RecursorCheckCalls (before : check.Checker) (declaration : env.Decl)
    (after : check.Checker) where
  parameters : Usize
  indices : Usize
  motives : Usize
  minors : Usize
  rules : alloc.vec.Vec env.Rule
  k : Bool
  parent : U32
  kind : declaration.kind = .Recursor parameters indices motives minors rules k parent
  levels : alloc.vec.Vec U32
  levelTerms : term.Terms
  levelCall : term.Terms.param_levels before.en.t declaration.params.deref = ok (levels, levelTerms)
  signatureLevel : U32
  signatureChecker : check.Checker
  signatureCheck : check.Checker.infer_sort {en := {before.en with t := levelTerms}} declaration.ty true =
    ok (.Ok signatureLevel, signatureChecker)
  parameterMotives : Usize
  parameterMotivesCall : Shared1Usize.Insts.CoreOpsArithAddShared0UsizeUsize.add parameters motives = ok parameterMotives
  prefixCount : Usize
  prefixCountCall : Usize.Insts.CoreOpsArithAddShared0UsizeUsize.add parameterMotives minors = ok prefixCount
  leadingCount : Usize
  leadingCountCall : Usize.Insts.CoreOpsArithAddShared0UsizeUsize.add prefixCount indices = ok leadingCount
  leadingArguments : alloc.vec.Vec U32
  signatureTail : U32
  telescopeChecker : check.Checker
  telescopeCall : check.Checker.telescope
    inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32ResultOptionU32Error
    signatureChecker declaration.ty leadingCount = ok (.Ok (leadingArguments, signatureTail), telescopeChecker)
  application : inductive.RecursorApp
  recursorName : application.name = declaration.name
  recursorLevels : application.levels = levels.deref
  prefixArguments : alloc.vec.Vec U32
  prefixCall : alloc.vec.Vec.truncate alloc.alloc.Global leadingArguments prefixCount = ok prefixArguments
  recursorPrefix : application.prefix = prefixArguments.deref
  ruleChecker : check.Checker
  majorType : U32
  majorBody : U32
  majorCall : check.Checker.pi telescopeChecker signatureTail = ok (.Ok (majorType, majorBody), ruleChecker)
  majorHead : U32
  majorArguments : small_args.Arguments
  majorUniverses : expr_ast.universe_args.UniverseArgs
  majorSpineCall : term.Terms.spine ruleChecker.en.t majorType = ok (majorHead, majorArguments)
  majorNode : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
    ruleChecker.en.t.scope.nodes (UScalar.cast .Usize majorHead) =
      ok (.Const application.induct majorUniverses)
  majorUniverseSlice : expr_ast.universe_args.UniverseArgs.Insts.CoreOpsDerefDerefSliceU32.deref
    majorUniverses = ok application.induct_levels
  majorArgumentSlice : small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref
    majorArguments = ok application.induct_args
  checked : RuleCheckSequence application ruleChecker rules.val after

/-- A passing recursor check supplies the signature check and the ordered calls for every proposed rule without using installed rule-typing certificates. -/
theorem recursor_rules_preActivation_checks {before after declaration}
    (run : inductive.recursor_rules_preserve_types before declaration = ok (.Ok (), after)) :
    Nonempty (RecursorCheckCalls before declaration after) := by
  unfold inductive.recursor_rules_preserve_types at run
  cases kind : declaration.kind <;> simp only [kind] at run
  all_goals try { simp at run }
  case Recursor params indices motives minors rules k parent =>
    obtain ⟨⟨levels, terms⟩, levelCall, run⟩ := bind_eq_ok run
    obtain ⟨⟨verdict, signature⟩, signatureCall, run⟩ := bind_eq_ok run
    cases verdict with
    | Err error => simp at run
    | Ok level =>
      obtain ⟨parameterMotives, parameterMotivesCall, run⟩ := bind_eq_ok run
      obtain ⟨prefixCount, prefixCountCall, run⟩ := bind_eq_ok run
      obtain ⟨leadingCount, leadingCountCall, run⟩ := bind_eq_ok run
      obtain ⟨⟨verdict, telescope⟩, telescopeCall, run⟩ := bind_eq_ok run
      cases verdict with
      | Err error => simp at run
      | Ok pair =>
        rcases pair with ⟨leadingArguments, rest⟩
        dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
        split at run
        · obtain ⟨_, _, run⟩ := bind_eq_ok run; simp at run
        · obtain ⟨prefixCountAgain, prefixCountAgainCall, run⟩ := bind_eq_ok run
          cases Result.ok_injective (prefixCountCall.symm.trans prefixCountAgainCall)
          obtain ⟨prefixArguments, prefixCall, run⟩ := bind_eq_ok run
          obtain ⟨⟨verdict, exposed⟩, majorCall, run⟩ := bind_eq_ok run
          cases verdict with
          | Err error => simp at run
          | Ok pair =>
            rcases pair with ⟨major, body⟩
            dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
            obtain ⟨⟨head, arguments⟩, majorSpineCall, run⟩ := bind_eq_ok run
            obtain ⟨storage, storageCall, run⟩ := bind_eq_ok run
            cases Result.ok_injective storageCall
            obtain ⟨offset, offsetCall, run⟩ := bind_eq_ok run
            have offsetEq : offset.val = head.val := by
              simp only [lift] at offsetCall
              cases Result.ok_injective offsetCall
              exact U32.cast_Usize_val_eq head
            obtain ⟨storedNode, indexed, run⟩ := bind_eq_ok run
            obtain ⟨node, cloned, run⟩ := bind_eq_ok run
            rw [Terms.clone_node storedNode] at cloned
            cases Result.ok_injective cloned
            cases storedNode <;> try { obtain ⟨_, _, run⟩ := bind_eq_ok run; simp at run }
            case Const =>
              rename_i majorName universeArguments originalRun
              dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
              obtain ⟨universeSlice, majorUniverseSlice, run⟩ := bind_eq_ok run
              obtain ⟨argumentSlice, majorArgumentSlice, run⟩ := bind_eq_ok run
              obtain ⟨iter, iteration, run⟩ := bind_eq_ok run
              simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter] at iteration
              cases Result.ok_injective iteration
              obtain ⟨out, checked, run⟩ := bind_eq_ok run
              have sequence := recursor_rule_loop_sequence _ _ _ _ checked
              cases out with
              | inl finish =>
                cases Result.ok_injective run
                exact ⟨{
                  parameters := params, indices := indices, motives := motives, minors := minors,
                  rules := rules, k := k, parent := parent, kind := kind,
                  levels := levels, levelTerms := terms, levelCall := levelCall,
                  signatureLevel := level, signatureChecker := signature, signatureCheck := signatureCall,
                  parameterMotives := parameterMotives, parameterMotivesCall := parameterMotivesCall,
                  prefixCount := prefixCount, prefixCountCall := prefixCountCall,
                  leadingCount := leadingCount, leadingCountCall := leadingCountCall,
                  leadingArguments := leadingArguments, signatureTail := rest, telescopeChecker := telescope,
                  telescopeCall := telescopeCall,
                  application := ⟨declaration.name, levels.deref, prefixArguments.deref, majorName, universeSlice, argumentSlice⟩,
                  checked := by simpa [alloc.vec.Vec.val] using sequence after (.inl rfl),
                  recursorName := rfl, recursorLevels := rfl,
                  prefixArguments := prefixArguments, prefixCall := prefixCall, recursorPrefix := rfl,
                  ruleChecker := exposed, majorType := major, majorBody := body, majorCall := majorCall,
                  majorHead := head, majorArguments := arguments, majorUniverses := universeArguments,
                  majorSpineCall := majorSpineCall,
                  majorNode := by
                    have castEq : offset = UScalar.cast .Usize head :=
                      UScalar.eq_of_val_eq (offsetEq.trans (U32.cast_Usize_val_eq head).symm)
                    simpa only [castEq] using indexed,
                  majorUniverseSlice := majorUniverseSlice, majorArgumentSlice := majorArgumentSlice }⟩
              | inr result =>
                cases Result.ok_injective run
                exact ⟨{
                  parameters := params, indices := indices, motives := motives, minors := minors,
                  rules := rules, k := k, parent := parent, kind := kind,
                  levels := levels, levelTerms := terms, levelCall := levelCall,
                  signatureLevel := level, signatureChecker := signature, signatureCheck := signatureCall,
                  parameterMotives := parameterMotives, parameterMotivesCall := parameterMotivesCall,
                  prefixCount := prefixCount, prefixCountCall := prefixCountCall,
                  leadingCount := leadingCount, leadingCountCall := leadingCountCall,
                  leadingArguments := leadingArguments, signatureTail := rest, telescopeChecker := telescope,
                  telescopeCall := telescopeCall,
                  application := ⟨declaration.name, levels.deref, prefixArguments.deref, majorName, universeSlice, argumentSlice⟩,
                  checked := by simpa [alloc.vec.Vec.val] using sequence after (.inr rfl),
                  recursorName := rfl, recursorLevels := rfl,
                  prefixArguments := prefixArguments, prefixCall := prefixCall, recursorPrefix := rfl,
                  ruleChecker := exposed, majorType := major, majorBody := body, majorCall := majorCall,
                  majorHead := head, majorArguments := arguments, majorUniverses := universeArguments,
                  majorSpineCall := majorSpineCall,
                  majorNode := by
                    have castEq : offset = UScalar.cast .Usize head :=
                      UScalar.eq_of_val_eq (offsetEq.trans (U32.cast_Usize_val_eq head).symm)
                    simpa only [castEq] using indexed,
                  majorUniverseSlice := majorUniverseSlice, majorArgumentSlice := majorArgumentSlice }⟩

/-- Every proposed recursor in an accepted computation phase has its pre-install checker creation, signature check and ordered successful rule checks. -/
theorem check_computation_rules_preActivation_checks {before after declarations}
    (run : inductive.check_computation_rules before declarations = ok (.Ok (), after)) :
    ∀ declaration ∈ declarations.val, ∃ start finish checker checked,
      start.env = before.env ∧
      inductive.check_recursor_rules start declaration = ok (.Ok (), finish) ∧
      check.Checker.new start.t start.env start.checks declaration.params = ok checker ∧
      checker.en.env = before.env ∧
      inductive.recursor_rules_preserve_types checker declaration = ok (.Ok (), checked) ∧
      Nonempty (RecursorCheckCalls checker declaration checked) := by
  unfold inductive.check_computation_rules at run
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at run
  intro declaration member
  obtain ⟨start, finish, call, environment, _⟩ :=
    check_computation_rules_loop_environments _ _ _ run declaration (by simpa using member)
  obtain ⟨checker, checked, created, checkerEnv, checking, _⟩ := check_recursor_rules_checker call
  exact ⟨start, finish, checker, checked, environment, call, created, checkerEnv.trans environment,
    checking, recursor_rules_preActivation_checks checking⟩

/-- The proposed rule list is checked to completion before the executable installation activates it. -/
structure CheckedRuleActivation (before after : parse.Input) (declarations : Slice env.Decl) where
  checked : parse.Input
  checking : inductive.check_computation_rules before declarations = ok (.Ok (), checked)
  installation : inductive.install_rules checked declarations = ok after

/-- Activation retains the actual earlier signature and rule-check calls for every proposed recursor. -/
theorem CheckedRuleActivation.calls {before after declarations}
    (activation : CheckedRuleActivation before after declarations) :
    ∀ declaration ∈ declarations.val, ∃ start finish checker checked,
      start.env = before.env ∧
      inductive.check_recursor_rules start declaration = ok (.Ok (), finish) ∧
      check.Checker.new start.t start.env start.checks declaration.params = ok checker ∧
      checker.en.env = before.env ∧
      inductive.recursor_rules_preserve_types checker declaration = ok (.Ok (), checked) ∧
      Nonempty (RecursorCheckCalls checker declaration checked) :=
  check_computation_rules_preActivation_checks activation.checking

end Kernel.Proof.Inductive
