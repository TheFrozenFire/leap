import Proof.Inductive.ConstructorInstallation
import Proof.Inductive.InstallerEntryInitialization

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive
open Nbe

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem extends_trans {a b c : World} (ab : WorldExtends a b) (bc : WorldExtends b c) :
    WorldExtends a c :=
  ⟨fun _ _ h => bc.node _ _ (ab.node _ _ h), fun _ _ h => bc.level _ _ (ab.level _ _ h),
    fun _ _ h => bc.decl _ _ (ab.decl _ _ h), bc.known.trans ab.known,
    fun n h => (bc.natOp n (ab.classIs h)).trans (ab.natOp n h), fun _ h => bc.authorized _ (ab.authorized _ h)⟩

private theorem related_exists {α β : Type} (relation : α → β → Prop) (items : List α)
    (readings : ∀ item ∈ items, ∃ value, relation item value) :
    ∃ values, List.Forall₂ relation items values := by
  induction items with
  | nil => exact ⟨[], .nil⟩
  | cons item rest ih =>
    obtain ⟨value, reading⟩ := readings item (by simp)
    obtain ⟨values, tail⟩ := ih (fun item member => readings item (by simp [member]))
    exact ⟨value :: values, .cons reading tail⟩

theorem slice_index_mem {α : Type} {v : Slice α} {i : Usize} {x : α} (h : Slice.index_usize v i = ok x) :
    x ∈ v.val := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y found
    have hy : y = x := Result.ok_injective h
    subst hy
    exact List.mem_of_getElem? (show v.val[i.val]? = some y by simpa using found)

/-- Members and constructors sharing one universe parameter list share the first member's. -/
theorem memberUniverses_of_shared {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {ps : List U32}
    (formers : ∀ former ∈ inds.val, former.d.params.val = ps)
    (constructors : ∀ ctor ∈ ctors.val, ctor.d.params.val = ps) :
    ∀ first, Slice.index_usize inds 0#usize = ok first →
      (∀ former ∈ inds.val, former.d.params = first.d.params) ∧ ∀ ctor ∈ ctors.val, ctor.d.params = first.d.params := by
  intro first head
  have hfirst := formers first (slice_index_mem head)
  exact ⟨fun former member => alloc.vec.Vec.ext _ _ ((formers former member).trans hfirst.symm),
    fun ctor member => alloc.vec.Vec.ext _ _ ((constructors ctor member).trans hfirst.symm)⟩

/-- Ordinary generation constructs the complete provisional checker state after
constructor installation from its actual type-former and constructor checks.
Both kinds of source certificates are retained at that checkpoint. -/
theorem generate_constructor_state
    {names before after inds ctors recnames declarations recursive reflexive entry parameters}
    (evaluator : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names entry)
    (snapshot : entry.en.t = before.t ∧ entry.en.env = before.env ∧ entry.en.s = before.checks)
    (bounds : CheckerPhaseBounds state.ghost entry.en.s)
    (known : nbe.Known.new entry.en.env = ok state.world.known)
    (closed : Needs.InstallerEntryConstructorClosure before.env)
    (universes : ∀ first, Slice.index_usize inds 0#usize = ok first →
      Levels.ParamsRead before.env.name_keys first.d.params.val parameters)
    (memberUniverses : ∀ first, Slice.index_usize inds 0#usize = ok first →
      (∀ former ∈ inds.val, former.d.params = first.d.params) ∧ ∀ ctor ∈ ctors.val, ctor.d.params = first.d.params)
    (formerInputs : ∀ former ∈ inds.val, ∃ cv, ConstantValReads before.t before.env former.d cv)
    (constructorInputs : ∀ ctor ∈ ctors.val, ∃ cv, ConstantValReads before.t before.env ctor.d cv)
    (natNames : ∀ ctor ∈ ctors.val,
      (CNameReads before.env ctor.d.name ConLeche.natZeroName → state.world.known.nat_zero = some ctor.d.name) ∧
      (CNameReads before.env ctor.d.name ConLeche.natSuccName → state.world.known.nat_succ = some ctor.d.name))
    (run : inductive.generate before inds ctors recnames =
      ok (.Ok (declarations, recursive, reflexive), after)) :
    ∃ input checked, ∃ first : inductive.Ind, ∃ parameterHandles : alloc.vec.Vec U32,
      ∃ levels result blockNames flag constructorInput installed,
      Slice.index_usize inds 0#usize = ok first ∧
      inductive.check_ctors input ctors inds parameterHandles.deref levels result blockNames = ok (.Ok flag, checked) ∧
      inductive.declare_constructors constructorInput ctors first.params = ok (.Ok (), installed) ∧
      constructorInput.t = checked.en.t ∧ constructorInput.env = input.en.env ∧
      constructorInput.checks = checked.en.s ∧
      ∃ target : ConstructorState names {en := {checked.en with env := installed.env}},
        WorldExtends state.world target.world ∧ CheckerPhaseBounds target.ghost checked.en.s ∧
        ReadingExtends before.t installed.t before.env installed.env ∧
        ConstructorParametersRead target parameterHandles ∧
        (∀ former ∈ inds.val, Nonempty (CheckedBody target.world parameters former.d.ty)) ∧
        (∀ ctor ∈ ctors.val, Nonempty (CheckedConstructorType target.world parameters ctor.d.ty)) := by
  classical
  obtain ⟨first, levels, terms, initial, formerChecker, parameterHandles, result, formerState,
    head, construction, created, formerChecking, formerGrowth, formerBounds, parameterReadings,
    resultReading, formerSources⟩ :=
    generate_type_former_sources evaluator readback gate state snapshot bounds known universes
      (by intro former member; obtain ⟨cv, reading⟩ := formerInputs former member; exact ⟨cv.type, reading.type⟩) run
  unfold inductive.generate at run
  obtain ⟨iter, iteration, run⟩ := bind_eq_ok run
  cases Result.ok_injective iteration
  obtain ⟨mapped, mapping, run⟩ := bind_eq_ok run
  cases Result.ok_injective mapping
  obtain ⟨blockNames, collection, run⟩ := bind_eq_ok run
  have namesEq := generate_names_spec collection
  have blockDeref : blockNames.deref = blockNames.slice := by
    apply Slice.ext
    simp only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val]
  rw [head] at run
  simp only [bind_ok] at run
  obtain ⟨ps, copied, run⟩ := bind_eq_ok run
  have copiedEq := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) copied
  subst ps
  rw [construction] at run
  simp only [bind_ok] at run
  obtain ⟨⟨takenTerms, _⟩, takeTerms, run⟩ := bind_eq_ok run
  have termsEq := mem_take_original takeTerms
  dsimp only at termsEq
  subst takenTerms
  obtain ⟨⟨takenStore, _⟩, takeStore, run⟩ := bind_eq_ok run
  have storeEq := mem_take_original takeStore
  dsimp only at storeEq
  subst takenStore
  obtain ⟨ps, copied, run⟩ := bind_eq_ok run
  have copiedEq := Reader.vec_clone_result (clone := core.clone.CloneU32) (fun _ => rfl) copied
  subst ps
  rw [created] at run
  simp only [bind_ok] at run
  rw [formerChecking] at run
  simp only [bind_ok] at run
  obtain ⟨saved, savedCall, run⟩ := bind_eq_ok run
  have savedEq := Reader.vec_clone_result (clone := BuiltinClone (U32 × Option U32)) (fun _ => rfl) savedCall
  subst saved
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at run
  obtain ⟨recursiveFlag, recursiveCall, run⟩ := bind_eq_ok run
  obtain ⟨⟨formerVerdict, withFormers⟩, formers, run⟩ := bind_eq_ok run
  cases formerVerdict with
  | Err error => simp at run
  | Ok success =>
    cases success
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
    obtain ⟨⟨takenTerms, _⟩, takeTerms, run⟩ := bind_eq_ok run
    have termsEq := mem_take_original takeTerms
    dsimp only at termsEq
    subst takenTerms
    obtain ⟨⟨takenStore, _⟩, takeStore, run⟩ := bind_eq_ok run
    have storeEq := mem_take_original takeStore
    dsimp only at storeEq
    subst takenStore
    obtain ⟨initialCtor, ctorCreated, run⟩ := bind_eq_ok run
    obtain ⟨⟨ctorVerdict, checked⟩, checking, run⟩ := bind_eq_ok run
    obtain ⟨savedCtor, savedCtorCall, run⟩ := bind_eq_ok run
    cases ctorVerdict with
    | Err error => simp at run
    | Ok flag =>
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
      obtain ⟨⟨constructorVerdict, installed⟩, constructors, run⟩ := bind_eq_ok run
      cases constructorVerdict with
      | Err error => simp at run
      | Ok success =>
        cases success
        obtain ⟨formerEnvironment, formerFrame, formerTrace⟩ := declare_checked_inductives_spec head formers
        have formerSnapshot : formerChecker.en.t = ({before with t := formerChecker.en.t, checks := formerChecker.en.s} : parse.Input).t ∧
            formerChecker.en.env = ({before with t := formerChecker.en.t, checks := formerChecker.en.s} : parse.Input).env :=
          ⟨rfl, formerGrowth.environment.trans snapshot.2.1⟩
        have firstReading : ReadingExtends before.t formerChecker.en.t before.env formerChecker.en.env := by
          simpa only [snapshot.1, snapshot.2.1] using formerGrowth.reading
        have formerReadings : ∀ former ∈ inds.val, ∃ ci,
            DeclReads formerChecker.en.t before.env
              (formerDeclaration first.params blockNames recursiveFlag former) ci := by
          intro former member
          obtain ⟨cv, signature⟩ := formerInputs former member
          have signature' := signature.mono firstReading
          have signature' : ConstantValReads formerChecker.en.t before.env former.d cv := by
            simpa only [formerGrowth.environment, snapshot.2.1] using signature'
          have blockReads : ∃ ns, List.Forall₂ (CNameReads before.env) blockNames.val ns := by
            rw [namesEq]
            apply related_exists
            intro handle member
            obtain ⟨former, included, rfl⟩ := List.mem_map.mp member
            obtain ⟨cv, signature⟩ := formerInputs former included
            exact ⟨cv.name, signature.nm⟩
          have ctorReads : ∃ ns, List.Forall₂ (CNameReads before.env) former.ctors.val ns := by
            rw [checked_constructor_lists formers former member]
            apply related_exists
            intro handle member
            obtain ⟨ctor, included, rfl⟩ := List.mem_map.mp member
            obtain ⟨cv, signature⟩ := constructorInputs ctor (List.mem_filter.mp included).1
            exact ⟨cv.name, signature.nm⟩
          obtain ⟨ns, blockRead⟩ := blockReads
          obtain ⟨cs, ctorRead⟩ := ctorReads
          exact ⟨_, .decl (cv := cv) ⟨signature'.nm, signature'.params, signature'.type⟩ (.inductiveK blockRead ctorRead)⟩
        have firstParameters : List.Forall₂ (CNameReads before.env) first.d.params.val parameters :=
          (universes first head).imp (fun _ _ h => h)
        have formerTrace' : Insertions formerChecker.en.env withFormers.env
            (inds.val.map (formerDeclaration first.params blockNames recursiveFlag)) := by
          simpa only [formerSnapshot.2, formerFrame, blockDeref] using formerTrace
        have formerUniverses := formerTrace'.declarationUniverseSupport formerState.invariant.world
          formerState.invariant.syntaxStored fun raw member info reading => by
            obtain ⟨former, included, rfl⟩ := List.mem_map.mp member
            have keys : withFormers.env.name_keys = before.env.name_keys := by
              simpa only [formerFrame] using formerTrace.nameKeys
            have parametersEq : info.params = parameters := by
              refine forall₂_functional (r := CNameReads withFormers.env) CNameReads.functional reading.params ?_
              rw [show (formerDeclaration first.params blockNames recursiveFlag former).params = first.d.params from
                (memberUniverses first head).1 former included]
              exact firstParameters.imp fun _ _ h => h.mono
                (show ReadingExtends before.t before.t before.env withFormers.env from
                  ⟨.refl _, .refl _, by rw [keys]; exact .refl _⟩)
            obtain ⟨certificate⟩ := formerSources former included
            refine ⟨⟨by rw [parametersEq, reading.ty]; exact certificate⟩, ?_, ?_⟩
            · intro value hints kind
              rw [reading.kind] at kind
              cases kind
            · intro np ni nm minors rules k parent kind
              rw [reading.kind] at kind
              cases kind
        obtain ⟨provisional, formerExtension, nodes, context, ghost, frame⟩ :=
          declare_checked_inductives_state (after := withFormers) (ctors := ctors)
            (ctorInput := {withFormers with t := checked.en.t, checks := checked.en.s}) formerState formerSnapshot head formerReadings
            (by simpa only [blockDeref] using formers) rfl constructors formerUniverses
        have provisionalKnown : nbe.Known.new withFormers.env = ok provisional.world.known := by
          rw [formerExtension.known, formerGrowth.world.known]
          have lookupEq : nbe.Known.new withFormers.env = nbe.Known.new before.env := by
            simpa only [formerFrame] using formerTrace.known
          rw [lookupEq, ← snapshot.2.1]
          exact known
        obtain ⟨restarted, sameWorld, sameContext, newGhost, newFrame, newBounds⟩ :=
          constructorState_restart (params := first.d.params) (parameters := parameters) (checker := initialCtor) provisional
            (by simpa only [ghost] using formerBounds.contexts)
            (by simpa only [ghost] using formerBounds.catalog)
            formerBounds.scopes provisionalKnown
            (by
              have read : List.Forall₂ (CNameReads before.env) first.d.params.val parameters :=
                (universes first head).imp (fun _ _ h => h)
              have keys : withFormers.env.name_keys = before.env.name_keys := by
                simpa only [formerFrame] using formerTrace.nameKeys
              exact read.imp (fun _ _ h => h.mono
                (show ReadingExtends before.t before.t before.env withFormers.env from
                  ⟨.refl _, .refl _, by rw [keys]; exact .refl _⟩))) (by simpa only [formerFrame] using ctorCreated)
        have ctorShape := checker_new_shape ctorCreated
        have ctorTerms : initialCtor.en.t = formerChecker.en.t := by
          simpa only [formerFrame] using ctorShape.1
        have ctorEnvironment : initialCtor.en.env = withFormers.env := ctorShape.2.1
        have nameKeys : withFormers.env.name_keys = before.env.name_keys := by
          simpa only [formerFrame] using formerTrace.nameKeys
        have inputGrowth : ReadingExtends before.t initialCtor.en.t before.env initialCtor.en.env :=
          ⟨by simpa only [ctorTerms] using firstReading.nodes,
            by simpa only [ctorTerms] using firstReading.levels,
            by rw [ctorEnvironment, nameKeys]; exact .refl _⟩
        have parameterRead : ∀ parameter ∈ parameterHandles.val, ∃ binder,
            OpenedLocal restarted parameter binder := by
          intro parameter member
          obtain ⟨binder, opened⟩ := parameterReadings parameter member
          have targetNames : ReadingExtends formerChecker.en.t initialCtor.en.t
              formerChecker.en.env initialCtor.en.env :=
            ⟨by rw [ctorTerms]; exact .refl _, by rw [ctorTerms]; exact .refl _, by
              rw [ctorEnvironment, formerGrowth.environment, snapshot.2.1, nameKeys]; exact .refl _⟩
          exact ⟨binder, by simpa only [sameContext, context] using opened.1.mono targetNames,
            by simpa only [sameContext, context] using opened.2⟩
        obtain ⟨sourceImage, sourceInstaller⟩ := formerState.invariant.world.installer
        have entryInstaller : InstallerInvariant initialCtor.en.t before.env sourceImage := by
          simpa only [ctorTerms, formerGrowth.environment, snapshot.2.1] using sourceInstaller
        have formerMetadata : ∀ former ∈ inds.val, ∃ ci,
            DeclReads initialCtor.en.t initialCtor.en.env
              (formerDeclaration first.params blockNames recursiveFlag former) ci := by
          intro former member
          obtain ⟨ci, reading⟩ := formerReadings former member
          exact ⟨ci, reading.mono ⟨by rw [ctorTerms]; exact .refl _,
            by rw [ctorTerms]; exact .refl _, by rw [ctorEnvironment, nameKeys]; exact .refl _⟩⟩
        have constructorMetadata : ∀ ctor ∈ ctors.val, ∃ ci,
            DeclReads initialCtor.en.t initialCtor.en.env (constructorDeclaration first.params ctor) ci := by
          intro ctor member
          obtain ⟨cv, reading⟩ := constructorInputs ctor member
          have reading' := reading.mono inputGrowth
          exact ⟨_, .decl (cv := cv) ⟨reading'.nm, reading'.params, reading'.type⟩ .constructorK⟩
        let sources : inductive.Ctor → ConLeche.Expr := fun ctor =>
          if h : ctor ∈ ctors.val then (constructorInputs ctor h).choose.type else .sort .zero
        have sourceReadings : ∀ ctor ∈ ctors.val,
            ExprReads initialCtor.en.t initialCtor.en.env noLocals ctor.d.ty (sources ctor) := by
          intro ctor member
          simp only [sources, dite_eq_left member]
          exact (constructorInputs ctor member).choose_spec.type.mono inputGrowth
        obtain ⟨constructorEnvironment', constructorFrame, constructorTrace⟩ := declare_constructors_spec constructors
        have finalNames : installed.env.name_keys = before.env.name_keys := by
          simpa only [constructorFrame, nameKeys] using constructorTrace.nameKeys
        obtain ⟨current, checkingGrowth, target, installationGrowth, targetBounds, targetContext,
            targetFrame, constructorSources⟩ := check_ctors_install_state
          (before := {before with t := formerChecker.en.t, checks := formerChecker.en.s})
          (withFormers := withFormers)
          (constructorInput := {withFormers with t := checked.en.t, checks := checked.en.s})
          (after := installed) evaluator readback gate
          restarted newBounds entryInstaller closed head (by simpa only [blockDeref] using formers) ctorEnvironment checking
          ctorEnvironment.symm constructors sources sourceReadings
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using parameterRead) formerMetadata constructorMetadata
          (by
            intro ctor member
            rw [(memberUniverses first head).2 ctor member, newFrame]
            exact firstParameters.imp fun _ _ h => h.mono inputGrowth)
          (by
            intro ctor member
            obtain ⟨zero, succ⟩ := natNames ctor member
            have knownEq : restarted.world.known = state.world.known :=
              (congrArg World.known sameWorld).trans (formerExtension.known.trans formerGrowth.world.known)
            rw [knownEq]
            simpa only [CNameReads, finalNames] using And.intro zero succ)
        have toFormer : WorldExtends state.world formerState.world := formerGrowth.world.toWorldExtends
        have toRestart : WorldExtends formerState.world restarted.world := by
          rw [sameWorld]
          exact formerExtension
        have total := extends_trans (extends_trans (extends_trans toFormer toRestart)
          checkingGrowth.world.toWorldExtends) installationGrowth
        have targetNames : ReadingExtends formerState.world.terms target.world.terms
            formerState.world.environment target.world.environment := by
          rw [← formerState.invariant.world.storage, ← target.invariant.world.storage,
            ← formerState.invariant.world.environment, ← target.invariant.world.environment]
          exact ⟨by simpa only [ctorTerms] using checkingGrowth.reading.nodes,
            by simpa only [ctorTerms] using checkingGrowth.reading.levels, by
              rw [formerGrowth.environment, snapshot.2.1, finalNames]; exact .refl _⟩
        have parametersEq : restarted.frame.params = parameters := by rw [newFrame]; rfl
        have outputGrowth : ReadingExtends before.t installed.t before.env installed.env :=
          ⟨by rw [constructorFrame]; exact inputGrowth.nodes.trans checkingGrowth.reading.nodes,
            by rw [constructorFrame]; exact inputGrowth.levels.trans checkingGrowth.reading.levels,
            by rw [finalNames]; exact .refl _⟩
        have finalReading : ReadingExtends checked.en.t checked.en.t checked.en.env installed.env :=
          ⟨.refl _, .refl _, by
            rw [checkingGrowth.environment, ctorEnvironment, finalNames, nameKeys]
            exact .refl _⟩
        refine ⟨_, checked, first, parameterHandles, levels.deref, result, blockNames.deref,
          flag, _, installed, head, checking, constructors, rfl, ctorEnvironment.symm, rfl,
          target, total, targetBounds, outputGrowth, ?_, ?_, ?_⟩
        · intro parameter member
          obtain ⟨binder, opened⟩ := parameterRead parameter member
          have current := opened.extend checkingGrowth
          exact ⟨binder, by simpa only [targetContext] using current.1.mono finalReading,
            by simpa only [targetContext] using current.2⟩
        · intro former member
          obtain ⟨certificate⟩ := formerSources former member
          exact ⟨certificate.mono targetNames⟩
        · simpa only [parametersEq] using constructorSources

end Kernel.Proof.Inductive
