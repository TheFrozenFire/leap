import Proof.Inductive.DeclarationInitialization
import Proof.Inductive.ParameterLevels
import Proof.Inductive.ExportLevelInvariant
import Proof.Native.TermsFrame
import Proof.Inductive.TypeFormerState
import Proof.Terms.NameExtension
import Proof.Inductive.AddInstallation
import Proof.Inductive.ReservedNameStorage
import Proof.Nbe.CheckedUniverseSupport
import Proof.Inductive.UniverseState

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

set_option backward.isDefEq.respectTransparency false

/-- The executed public preparation propagates declaration-input storage,
node bounds and formal parameter readings to the nested generator's input. -/
theorem InstallerPreparation.storage {before prepared inds recnames assignment parameters}
    (preparation : InstallerPreparation before prepared inds recnames)
    (arena : Terms.StoreInvariant before.t before.env assignment)
    (bound : (arenaData before.t.scope.nodes).length ≤ U32.max)
    (universes : Levels.ParamsRead before.env.name_keys preparation.first.d.params.val parameters) :
    Terms.StoreInvariant prepared.t prepared.env assignment ∧
      (arenaData prepared.t.scope.nodes).length ≤ U32.max ∧
      Levels.ParamsRead prepared.env.name_keys preparation.first.d.params.val parameters ∧
      ReadingExtends before.t prepared.t before.env prepared.env ∧
      nbe.Store.Insts.CoreDefaultDefault.default = ok prepared.checks := by
  have parametersRead : Levels.ParamsRead before.env.name_keys
      preparation.first.d.params.deref.val parameters := by
    simpa only [alloc.vec.Vec.val, alloc.vec.Vec.deref, Slice.from_val] using universes
  obtain ⟨stored, growth, _⟩ := parameter_levels_spec arena parametersRead preparation.construction
  have scope := parameter_levels_scope preparation.construction
  have levelBound : (arenaData preparation.terms.scope.nodes).length ≤ U32.max := by
    simpa only [scope] using bound
  obtain ⟨finalStore, finalBound, finalParameters, namingGrowth, store⟩ :=
    reserved_recursor_names_storage
      (before := {before with t := preparation.terms, checks := preparation.store})
      stored levelBound universes preparation.naming
  refine ⟨finalStore, finalBound, finalParameters, ?_, ?_⟩
  · exact ⟨fun _ _ h => namingGrowth.nodes _ _ (growth.nodes _ _ h),
      fun _ _ h => namingGrowth.levels _ _ (growth.levels _ _ h), namingGrowth.names⟩
  · simpa only [store] using preparation.default

/-- Structural matching follows the term arena when only universe levels are
appended, before any checker or evaluator store has been initialized. -/
theorem structural_world_withLevels {W names engine terms assignment}
    (matching : StructuralWorldMatches W names engine)
    (nodes : W.SyntaxStored)
    (scope : terms.scope = engine.t.scope)
    (levels : arenaData engine.t.u.levels <+: arenaData terms.u.levels)
    (wellformed : Terms.TermsWF terms engine.env assignment) :
    WorldExtends W (worldWithLevels W engine terms) ∧
      StructuralWorldMatches (worldWithLevels W engine terms) names {engine with t := terms} := by
  have levelGrowth := arenaExtends_of_prefix levels
  have reads : ∀ handle value, W.level handle = some value →
      (worldWithLevels W engine terms).level handle = some value := by
    intro handle value present
    obtain ⟨levelExpr, reading, rfl⟩ := matching.levels handle value present
    rw [matching.nameKeys] at reading
    have targetRead := reading.mono (.refl _) levelGrowth
    have existsRead : ∃ levelExpr, LevelReads engine.env.name_keys terms.u.levels handle levelExpr :=
      ⟨levelExpr, targetRead⟩
    simp only [worldWithLevels, NeedsBE.sourceLevels, dite_eq_left existsRead]
    rw [targetRead.functional existsRead.choose_spec]
  refine ⟨⟨fun _ _ h => h, reads, fun _ _ h => h, rfl, fun _ _ => rfl, fun _ h => h⟩, ?_⟩
  refine ⟨matching.nameKeys, ?_, ?_, matching.decls, ?_, matching.known, matching.natOp,
    ?_, ?_, matching.natConstructors, rfl, matching.environment, matching.constructorFields, ?_⟩
  · intro view handle node viewed stored
    cases Result.ok_injective viewed
    apply matching.terms _ handle node rfl
    simpa only [nbe.View.node, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, scope] using stored
  · intro handle value present
    simp only [worldWithLevels, NeedsBE.sourceLevels] at present
    split at present
    · rename_i existsRead
      cases present
      exact ⟨existsRead.choose, by simpa only [matching.nameKeys] using existsRead.choose_spec, rfl⟩
    · cases present
  · obtain ⟨image, invariant⟩ := matching.installer
    exact ⟨image, installer_terms_mono invariant
      ⟨by rw [scope]; exact .refl _, levelGrowth, .refl _⟩ wellformed.nodes wellformed.levels.storage⟩
  · intro handle authorized
    exact matching.authorized handle (Native.nativeTermsFrame _ _ _ handle
      ⟨matching.installer.choose, matching.installer.choose_spec.reading⟩
      (by simpa only [scope] using wellformed.nodes) wellformed.nodes
      matching.installer.choose_spec.lookup.levelStorage wellformed.levels.storage
      (by rw [scope]) levels authorized)
  · exact NeedsBE.levelsComplete_of_construction wellformed.levels rfl
  · let target := worldWithLevels W engine terms
    have targetNodes : target.SyntaxStored := by
      intro handle
      change W.node handle = (arenaData terms.scope.nodes)[handle.val]?
      rw [scope, matching.storage]
      exact nodes handle
    have targetLevels : ∀ handle level, LevelReads engine.env.name_keys terms.u.levels handle level →
        target.level handle = some (fun assignment => level.eval assignment) := by
      intro handle level reading
      have existsRead : ∃ levelExpr, LevelReads engine.env.name_keys terms.u.levels handle levelExpr :=
        ⟨level, reading⟩
      simp only [target, worldWithLevels, NeedsBE.sourceLevels, dite_eq_left existsRead]
      rw [reading.functional existsRead.choose_spec]
    have template : ∀ {parameters term expression}, UniverseTemplateSupport W parameters term →
        ExprReads engine.t engine.env noLocals term expression → UniverseTemplateSupport target parameters term := by
      intro parameters term expression support reading
      have sourceReading : ExprReads W.terms W.environment noLocals term expression := by
        simpa only [matching.storage, matching.environment] using reading
      have targetReading : ExprReads target.terms target.environment noLocals term expression := by
        simpa only [target, worldWithLevels, matching.environment] using
          reading.mono ⟨by rw [scope]; exact .refl _, levelGrowth, .refl _⟩
      refine ⟨TermScoped.congr (W := W) (W' := target) rfl support.1, ?_⟩
      intro level leaf left right agree
      have sourceAgreement := (sourceReading.universeAgreement_of_levels
        (fun handle level read => matching.level_of_read
          (by simpa only [matching.environment, matching.storage, matching.nameKeys] using read))
        nodes left right).mp (fun level leaf => support.2 level leaf left right agree)
      exact ((targetReading.universeAgreement_of_levels
        (fun handle level read => targetLevels handle level
          (by simpa only [target, worldWithLevels, matching.environment] using read))
        targetNodes left right).mpr sourceAgreement) level leaf
    constructor
    · intro handle declaration found
      obtain ⟨raw, lookup, info⟩ := matching.declLookup found
      obtain ⟨image, reading⟩ := matching.installedDecl lookup
      cases reading with
      | decl signature body =>
        exact template (matching.declarationUniverses.types handle declaration found)
          (by simpa only [info.ty] using signature.type)
    · intro handle declaration value hints found kind safe
      obtain ⟨raw, lookup, info⟩ := matching.declLookup found
      obtain ⟨image, reading⟩ := matching.installedDecl lookup
      cases reading with
      | decl signature body =>
        rw [← info.kind, kind] at body
        cases body with
        | definition reading =>
          exact template (matching.declarationUniverses.definitions handle declaration value hints found kind safe) reading
    · intro handle declaration np ni nm minors rules k parent rule found kind member
      obtain ⟨raw, lookup, info⟩ := matching.declLookup found
      obtain ⟨image, reading⟩ := matching.installedDecl lookup
      cases reading with
      | decl signature body =>
        rw [← info.kind, kind] at body
        cases body with
        | recursor readings =>
          obtain ⟨rhs, included, reading⟩ := forall₂_mem_left readings member
          cases reading with
          | rule nameRead expression =>
            exact template (matching.declarationUniverses.rules handle declaration np ni nm minors rules k parent rule
              found kind member) expression

/-- The input arena invariant and node bound initialize the actual default-store
checker after construction of the declaration's formal universe levels. -/
theorem checker_default_after_parameter_levels
    {W names engine terms levelTerms environment assignment store params parameters levels checker}
    (matching : StructuralWorldMatches W names engine)
    (nodes : W.SyntaxStored)
    (inputTerms : engine.t = terms) (inputEnvironment : engine.env = environment)
    (arena : Terms.StoreInvariant terms environment assignment)
    (bound : (arenaData terms.scope.nodes).length ≤ U32.max)
    (universes : Levels.ParamsRead environment.name_keys params.val parameters)
    (known : nbe.Known.new environment = ok W.known)
    (construction : term.Terms.param_levels terms params.deref = ok (levels, levelTerms))
    (default : nbe.Store.Insts.CoreDefaultDefault.default = ok store)
    (created : check.Checker.new levelTerms environment store params = ok checker) :
    ∃ target, WorldExtends W target ∧
      Inv target (checkerInitialGhost checker.en parameters)
        (checkerInitialFrame checker.en parameters) names checker.en ∧
      Terms.StoreInvariant checker.en.t environment assignment ∧
      CheckerPhaseBounds (checkerInitialGhost checker.en parameters) checker.en.s ∧
      ReadingExtends terms checker.en.t environment environment := by
  have parameterReadings : Levels.ParamsRead environment.name_keys params.deref.val parameters := by
    simpa only [alloc.vec.Vec.val, alloc.vec.Vec.deref, Slice.from_val] using universes
  have checkerUniverses : List.Forall₂ (CNameReads environment) params.val parameters :=
    universes.imp (fun _ _ reading => reading)
  obtain ⟨stored, growth, readings⟩ := parameter_levels_spec arena parameterReadings construction
  have scope : levelTerms.scope = terms.scope := by
    unfold term.Terms.param_levels at construction
    obtain ⟨_, _, construction⟩ := Proof.Fixpoint.bind_eq_ok construction
    cases Result.ok_injective construction
    rfl
  have stored' : Terms.TermsWF levelTerms engine.env assignment := by
    simpa only [inputEnvironment] using stored.terms
  obtain ⟨extension, representation⟩ := structural_world_withLevels matching nodes
    (scope.trans (congrArg term.Terms.scope inputTerms.symm))
    (by rw [inputTerms]; exact prefix_of_arenaExtends growth.levels) stored'
  let target := worldWithLevels W engine levelTerms
  have targetNodes : target.SyntaxStored := by
    intro handle
    change W.node handle = (arenaData levelTerms.scope.nodes)[handle.val]?
    rw [scope, ← inputTerms, matching.storage]
    exact nodes handle
  have targetKnown : nbe.Known.new environment = ok target.known := known
  have current := checker_new_structural_world representation targetNodes rfl inputEnvironment.symm
    targetKnown created
  have checkerBound : (arenaData levelTerms.scope.nodes).length ≤ U32.max := by
    rw [scope]
    exact bound
  obtain ⟨termsEq, _, _⟩ := checker_new_shape created
  exact ⟨target, extension,
    checker_new_default_inv target default created current targetNodes stored.terms checkerBound checkerUniverses,
    by simpa only [termsEq] using stored,
    checker_new_default_phaseBounds target default created,
    by simpa only [termsEq] using growth⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Parameter-local preparation propagates the complete entry state through
its actual local allocations and substitutions. -/
theorem param_locals_loop_state (names : verified_arena.Arena env.NameKey)
    (gate : Needs.NativeTermsFrame) :
    ∀ iter before type parameters output after,
      inductive.param_locals_loop iter before type parameters = ok (.Ok output, after) →
      ∀ state : ConstructorState names before,
      (∃ expression, ExprReads before.en.t before.en.env (localTypes state.context) type expression) →
      ConstructorParametersRead state parameters →
      ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
        ConstructorParametersRead target output := by
  partial_induct inductive.param_locals_loop
  intro rec ih iter before type parameters output after run state source inputs
  dsimp only at run
  obtain ⟨⟨item, rest⟩, _, run⟩ := Proof.Fixpoint.bind_eq_ok run
  cases item with
  | none =>
    cases Result.ok_injective run
    exact ⟨state, ⟨rfl, List.prefix_refl _, List.prefix_refl _,
      TermsWorldExtends.refl _ _ _, List.prefix_refl _, .refl _, .refl _ _, rfl⟩, inputs⟩
  | some position =>
    simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at run
    obtain ⟨node, indexed, run⟩ := Proof.Fixpoint.bind_eq_ok run
    have stored : (arenaData before.en.t.scope.nodes)[type.val]? = some node := by
      simpa using Terms.node_index indexed state.store.terms.nodes
    obtain ⟨expression, reading⟩ := source
    obtain ⟨actual, entry, shape⟩ := Terms.exprReads_node reading
    have equal := Option.some.inj (entry.symm.trans stored)
    subst node
    cases shape with
    | pi domain body =>
      obtain ⟨⟨handle, allocated⟩, allocation, run⟩ := Proof.Fixpoint.bind_eq_ok run
      obtain ⟨pushed, push, run⟩ := Proof.Fixpoint.bind_eq_ok run
      obtain ⟨⟨substituted, terms⟩, substitution, run⟩ := Proof.Fixpoint.bind_eq_ok run
      obtain ⟨allocatedState, allocationGrowth, _, localOpened⟩ :=
        constructorState_local_opened gate state domain allocation
      obtain ⟨substitutedState, substitutionGrowth, resultRead⟩ :=
        constructorState_subst gate allocatedState (allocationGrowth.expr body) localOpened.1 substitution
      have growth := allocationGrowth.trans substitutionGrowth
      obtain ⟨target, remaining, outputRead⟩ := ih _ _ _ _ _ _ run substitutedState
        ⟨_, resultRead⟩ (by
          intro parameter member
          rw [Levels.vec_push_val push] at member
          rcases List.mem_append.mp member with member | member
          · exact inputs.mono growth parameter member
          · simp only [List.mem_singleton] at member
            subst parameter
            exact ⟨_, localOpened.extend substitutionGrowth⟩)
      exact ⟨target, growth.trans remaining, outputRead⟩
    | _ =>
      obtain ⟨_, _, run⟩ := Proof.Fixpoint.bind_eq_ok run
      cases Result.ok_injective run

/-- The first nested-preparation telescope is built from the initialized checker,
with no independent phase-state or issuance-bound assumption. -/
theorem param_locals_state {names before type count output after expression}
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names before)
    (reading : ExprReads before.en.t before.en.env (localTypes state.context) type expression)
    (run : inductive.param_locals before type count = ok (.Ok output, after)) :
    ∃ target : ConstructorState names after, ConstructorStateExtension state target ∧
      ConstructorParametersRead target output := by
  exact param_locals_loop_state names gate _ _ _ _ _ _ run state ⟨_, reading⟩
    (by intro parameter member; simp [alloc.vec.Vec.val, alloc.vec.Vec.new, alloc.vec.Vec.from, Slice.from_val] at member)

/-- Successful nested preparation starts its actual checker from the input
storage facts, then propagates its full invariant and issuance bounds through
parameter-local creation to the returned parser snapshot. -/
theorem nested_new_initialized
    {before after : parse.Input} {inds ctors nested W names sourceStore sourceParams sourceChecker
      assignment parameters}
    (sourceCreated : check.Checker.new before.t before.env sourceStore sourceParams = ok sourceChecker)
    (matching : StructuralWorldMatches W names sourceChecker.en) (nodes : W.SyntaxStored)
    (arena : Terms.StoreInvariant before.t before.env assignment)
    (bound : (arenaData before.t.scope.nodes).length ≤ U32.max)
    (universes : ∀ first, Slice.index_usize inds 0#usize = ok first →
      Levels.ParamsRead before.env.name_keys first.d.params.val parameters)
    (readings : ∀ first, Slice.index_usize inds 0#usize = ok first →
      ∃ expression, ExprReads before.t before.env noLocals first.d.ty expression)
    (default : nbe.Store.Insts.CoreDefaultDefault.default = ok before.checks)
    (run : inductive.Nested.new before inds ctors = ok (.Ok nested, after)) :
    ∃ (checker : check.Checker) (target : ConstructorState names checker),
      checker.en.t = after.t ∧ checker.en.env = after.env ∧ checker.en.s = after.checks ∧
      checker.en.locals = nested.locals ∧
      CheckerPhaseBounds target.ghost checker.en.s ∧
      ConstructorParametersRead target nested.params ∧
      ReadingExtends before.t after.t before.env after.env ∧ WorldExtends W target.world := by
  unfold inductive.Nested.new at run
  obtain ⟨first, head, run⟩ := Proof.Fixpoint.bind_eq_ok run
  obtain ⟨ps, cloned, run⟩ := Proof.Fixpoint.bind_eq_ok run
  have psEq := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) cloned
  subst ps
  obtain ⟨⟨levels, terms⟩, construction, run⟩ := Proof.Fixpoint.bind_eq_ok run
  obtain ⟨⟨takenTerms, _⟩, takeTerms, run⟩ := Proof.Fixpoint.bind_eq_ok run
  have termsEq := mem_take_original takeTerms
  dsimp only at termsEq
  subst takenTerms
  obtain ⟨⟨takenStore, _⟩, takeStore, run⟩ := Proof.Fixpoint.bind_eq_ok run
  have storeEq := mem_take_original takeStore
  dsimp only at storeEq
  subst takenStore
  obtain ⟨ps', cloned', run⟩ := Proof.Fixpoint.bind_eq_ok run
  have psEq' := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) cloned'
  subst ps'
  obtain ⟨entry, created, run⟩ := Proof.Fixpoint.bind_eq_ok run
  obtain ⟨⟨verdict, checker⟩, preparation, run⟩ := Proof.Fixpoint.bind_eq_ok run
  obtain ⟨locals, copiedLocals, run⟩ := Proof.Fixpoint.bind_eq_ok run
  have localsEq := Reader.vec_clone_result (clone := BuiltinClone (U32 × Option U32))
    (fun _ => rfl) copiedLocals
  subst locals
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at run
  cases verdict with
  | Err error => cases Result.ok_injective run
  | Ok output =>
    obtain ⟨_, _, run⟩ := Proof.Fixpoint.bind_eq_ok run
    obtain ⟨_, _, run⟩ := Proof.Fixpoint.bind_eq_ok run
    obtain ⟨_, _, run⟩ := Proof.Fixpoint.bind_eq_ok run
    cases Result.ok_injective run
    let ambient : AmbientLocals [] := ⟨fun _ => .sort .zero, by simp [localTypes]⟩
    have inputStore : Terms.StoreInvariant before.t before.env ambient.assignment :=
      arena.rebind (fun _ => ⟨_, rfl⟩)
    have sourceShape := checker_new_shape sourceCreated
    have known : nbe.Known.new before.env = ok W.known :=
      matching.known ▸ checker_new_known sourceCreated
    obtain ⟨world, extension, invariant, stored, bounds, growth⟩ :=
      checker_default_after_parameter_levels matching nodes sourceShape.1 sourceShape.2.1
        inputStore bound (universes first head) known construction default created
    obtain ⟨_, environmentEq, _, empty, _⟩ := checker_new_shape created
    let initial : ConstructorState names entry :=
      ⟨world, _, _, [], ambient, invariant,
        by simpa only [environmentEq] using stored,
        by simp [LocalContextReads, empty]⟩
    obtain ⟨expression, sourceRead⟩ := readings first head
    have inputRead : ExprReads entry.en.t entry.en.env (localTypes initial.context) first.d.ty expression := by
      have targetRead := sourceRead.mono growth
      rw [environmentEq]
      exact exprReads_assignment_mono targetRead (by intro index type impossible; cases impossible)
    obtain ⟨target, resultGrowth, parameterRead⟩ :=
      param_locals_state Native.nativeTermsFrame initial inputRead preparation
    refine ⟨checker, target, rfl, ?_, rfl, rfl, resultGrowth.bounds bounds, parameterRead, ?_, ?_⟩
    · exact resultGrowth.environment.trans environmentEq
    · exact ⟨fun _ _ h => resultGrowth.reading.nodes _ _ (growth.nodes _ _ h),
        fun _ _ h => resultGrowth.reading.levels _ _ (growth.levels _ _ h),
        .refl _⟩
    · have last := resultGrowth.world.toWorldExtends
      exact ⟨fun _ _ h => last.node _ _ (extension.node _ _ h),
        fun _ _ h => last.level _ _ (extension.level _ _ h),
        fun _ _ h => last.decl _ _ (extension.decl _ _ h),
        last.known.trans extension.known, fun n h => (last.natOp n (extension.classIs h)).trans (extension.natOp n h),
        fun _ h => last.authorized _ (extension.authorized _ h)⟩

/-- Ordinary generation's first checking phase propagates the readable entry
state through formal-level construction and actual reused-store checker
creation, then issues every type-former signature source and the saved
parameter telescope. Its entry snapshot can be the output of nested
preparation, including when expansion produces no auxiliary declarations. -/
theorem generate_type_former_sources
    {names before after inds ctors recnames declarations recursive reflexive entry parameters}
    (evaluator : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names entry)
    (snapshot : entry.en.t = before.t ∧ entry.en.env = before.env ∧ entry.en.s = before.checks)
    (bounds : CheckerPhaseBounds state.ghost entry.en.s)
    (known : nbe.Known.new entry.en.env = ok state.world.known)
    (universes : ∀ first, Slice.index_usize inds 0#usize = ok first →
      Levels.ParamsRead before.env.name_keys first.d.params.val parameters)
    (readings : ∀ former ∈ inds.val, ∃ expression,
      ExprReads before.t before.env noLocals former.d.ty expression)
    (run : inductive.generate before inds ctors recnames =
      ok (.Ok (declarations, recursive, reflexive), after)) :
    ∃ first levels terms initial checked output result, ∃ target : ConstructorState names checked,
      Slice.index_usize inds 0#usize = ok first ∧
      term.Terms.param_levels before.t first.d.params.deref = ok (levels, terms) ∧
      check.Checker.new terms before.env before.checks first.d.params = ok initial ∧
      inductive.check_type_formers initial inds first.params (alloc.vec.Vec.new U32) =
        ok (.Ok result, checked, output) ∧
      CheckingJobExtension state target ∧ CheckerPhaseBounds target.ghost checked.en.s ∧
      ConstructorParametersRead target output ∧
      (∃ level, LevelReads checked.en.env.name_keys checked.en.t.u.levels result level) ∧
      ∀ former ∈ inds.val, Nonempty (CheckedBody target.world parameters former.d.ty) := by
  unfold inductive.generate at run
  obtain ⟨iter, iteration, run⟩ := Proof.Fixpoint.bind_eq_ok run
  cases Result.ok_injective iteration
  obtain ⟨mapped, mapping, run⟩ := Proof.Fixpoint.bind_eq_ok run
  cases Result.ok_injective mapping
  obtain ⟨sourceNames, collection, run⟩ := Proof.Fixpoint.bind_eq_ok run
  obtain ⟨first, head, run⟩ := Proof.Fixpoint.bind_eq_ok run
  obtain ⟨ps, copiedParameters, run⟩ := Proof.Fixpoint.bind_eq_ok run
  have copied := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) copiedParameters
  subst ps
  obtain ⟨⟨levels, terms⟩, construction, run⟩ := Proof.Fixpoint.bind_eq_ok run
  obtain ⟨⟨takenTerms, _⟩, takeTerms, run⟩ := Proof.Fixpoint.bind_eq_ok run
  have termsEq := mem_take_original takeTerms
  dsimp only at termsEq
  subst takenTerms
  obtain ⟨⟨takenStore, _⟩, takeStore, run⟩ := Proof.Fixpoint.bind_eq_ok run
  have storeEq := mem_take_original takeStore
  dsimp only at storeEq
  subst takenStore
  obtain ⟨ps, copiedParameters, run⟩ := Proof.Fixpoint.bind_eq_ok run
  have copied := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) copiedParameters
  subst ps
  obtain ⟨initial, created, run⟩ := Proof.Fixpoint.bind_eq_ok run
  obtain ⟨⟨verdict, checked, output⟩, checking, run⟩ := Proof.Fixpoint.bind_eq_ok run
  obtain ⟨_, _, run⟩ := Proof.Fixpoint.bind_eq_ok run
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at run
  cases verdict with
  | Err error => simp at run
  | Ok result =>
    have levelsRun : term.Terms.param_levels entry.en.t first.d.params.deref = ok (levels, terms) := by
      simpa only [snapshot.1] using construction
    have inputUniverses : Levels.ParamsRead entry.en.env.name_keys first.d.params.deref.val parameters := by
      simpa only [snapshot.2.1, alloc.vec.Vec.val, alloc.vec.Vec.deref, Slice.from_val] using universes first head
    obtain ⟨leveled, levelGrowth, _, leveledGhost, _, _⟩ :=
      constructorState_param_levels gate state inputUniverses levelsRun
    have leveledBounds : CheckerPhaseBounds leveled.ghost entry.en.s := by
      rw [leveledGhost]
      exact bounds
    have leveledKnown : nbe.Known.new entry.en.env = ok leveled.world.known := by
      rw [levelGrowth.world.known]
      exact known
    have created' : check.Checker.new terms entry.en.env entry.en.s first.d.params = ok initial := by
      simpa only [snapshot.2.1, snapshot.2.2] using created
    have freshUniverses : List.Forall₂ (CNameReads entry.en.env) first.d.params.deref.val parameters :=
      inputUniverses.imp (fun _ _ reading => reading)
    obtain ⟨fresh, sameWorld, _, _, freshFrame, freshBounds⟩ := constructorState_fresh leveled
      leveledBounds.contexts leveledBounds.catalog leveledBounds.scopes leveledKnown
      (by simpa only [alloc.vec.Vec.val, alloc.vec.Vec.deref, Slice.from_val] using freshUniverses) created'
    obtain ⟨initialTerms, initialEnv, _⟩ := checker_new_shape created'
    have readable : ∀ former ∈ inds.val, ∃ expression,
        ExprReads initial.en.t initial.en.env noLocals former.d.ty expression := by
      intro former member
      obtain ⟨expression, reading⟩ := readings former member
      have sourceReading : ExprReads entry.en.t entry.en.env noLocals former.d.ty expression := by
        simpa only [snapshot.1, snapshot.2.1] using reading
      exact ⟨expression, by
        rw [initialTerms, initialEnv]
        exact sourceReading.mono levelGrowth.reading⟩
    obtain ⟨target, checkingGrowth, targetBounds, outputRead, resultRead, sources⟩ :=
      check_type_formers_source_certificates evaluator readback gate fresh freshBounds
        (by intro parameter member
            simp [alloc.vec.Vec.val, alloc.vec.Vec.new, alloc.vec.Vec.from, Slice.from_val] at member)
        readable checking
    have parametersEq : fresh.frame.params = parameters := by rw [freshFrame]; rfl
    have firstExtension : CheckingJobExtension state fresh := by
      exact ⟨initialEnv, by simpa only [initialTerms] using levelGrowth.nodes,
        by simpa only [initialTerms] using levelGrowth.levels,
        by simpa only [sameWorld, initialTerms] using levelGrowth.world⟩
    have lastExtension : CheckingJobExtension fresh target :=
      ⟨checkingGrowth.environment, checkingGrowth.nodes, checkingGrowth.levels, checkingGrowth.world⟩
    exact ⟨first, levels, terms, initial, checked, output, result, target, head, construction, created,
      checking, firstExtension.trans lastExtension, targetBounds, outputRead, resultRead,
      by simpa only [parametersEq] using sources⟩

end Kernel.Proof.Inductive
