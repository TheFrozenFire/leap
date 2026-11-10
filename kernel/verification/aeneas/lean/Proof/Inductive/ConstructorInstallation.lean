import Proof.Inductive.ProvisionalConstructorMetadata
import Proof.Inductive.ConstructorPackageMetadata
import Proof.Inductive.CheckedConstructorParent
import Proof.Inductive.ConcreteConstructorTelescope
import Proof.Inductive.EvaluatorIssuance
import Proof.Inductive.ConstructorTelescopeTyping

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

set_option backward.isDefEq.respectTransparency false

/-- A complete declaration image has correct projection metadata when every
present constructor selected by a singleton former has the recorded parent
and parameter count. -/
theorem projections_of_singleton_links {terms environment image}
    (reading : EnvironmentReads terms environment image)
    (coherent : LookupCoherent terms environment image)
    (links : ∀ handle raw np ni ctors recursive reflexive nested all ctor cd parent params fields,
      lookupDecl environment handle = ok (some raw) →
      raw.kind = .Inductive np ni ctors recursive reflexive nested all → ctors.val = [ctor] →
      lookupDecl environment ctor = ok (some cd) → cd.kind = .Constructor parent params fields →
      parent = handle ∧ params = np) :
    ∀ table ∈ image.tables, ∃ id d np ni ctors recursive reflexive nested all ctor cd nf,
      CNameReads environment id table.structName ∧ lookupDecl environment id = ok (some d) ∧
      d.kind = .Inductive np ni ctors recursive reflexive nested all ∧ ctors.val = [ctor] ∧
      lookupDecl environment ctor = ok (some cd) ∧ cd.kind = .Constructor id np nf ∧
      table.numParams = np.val ∧ table.numFields = nf.val := by
  intro table member
  have tables : image.tables = projectionTables image.consts := by cases reading; rfl
  rw [tables] at member
  obtain ⟨ci, included, computed⟩ := List.mem_filterMap.mp member
  obtain ⟨handle, raw, found, read⟩ := (reading.mem_iff ci).mp included
  cases read with
  | decl signature kindRead =>
    generalize kind : raw.kind = rawKind at kindRead
    cases kindRead <;> simp only [projectionTable] at computed <;> try contradiction
    case inductiveK np ni ctors recursive reflexive nested all ns cs nsRead csRead =>
      cases cs with
      | nil => simp at computed
      | cons cn tail =>
        cases tail with
        | cons next tail => cases tail <;> simp at computed
        | nil =>
          obtain ⟨ctor, singleton⟩ := List.length_eq_one_iff.mp (by simpa using csRead.length_eq)
          have named : CNameReads environment ctor cn := by
            rw [singleton] at csRead
            cases csRead with | cons named _ => exact named
          cases selected : image.consts.find? (fun item => item.name == cn) with
          | none => simp [selected] at computed
          | some ctorImage =>
            obtain ⟨ctorHandle, cd, ctorFound, ctorRead⟩ :=
              (reading.mem_iff ctorImage).mp (List.mem_of_find?_eq_some selected)
            have nameEq : ctorImage.name = cn := by simpa using List.find?_some selected
            have ctorName := ctorRead.name
            rw [coherent.keys _ _ ctorFound, nameEq] at ctorName
            have handleEq := coherent.names _ _ _ ctorName named
            subst ctorHandle
            cases ctorRead with
            | decl ctorSignature ctorKindRead =>
              generalize ctorKind : cd.kind = rawCtorKind at ctorKindRead
              cases ctorKindRead <;> simp only [selected] at computed <;> try contradiction
              case constructorK parent params fields =>
                obtain ⟨parentEq, paramsEq⟩ := links _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  found kind singleton ctorFound ctorKind
                subst parent
                subst params
                cases Option.some.inj computed
                exact ⟨handle, raw, np, ni, ctors, recursive, reflexive, nested, all, ctor, cd, fields,
                  by simpa only [coherent.keys _ _ found] using signature.nm,
                  found, kind, singleton, ctorFound, ctorKind, rfl, rfl⟩

/-- Whole checked packages preserve the installer invariant from a completed
entry environment. Entry constructor closure keeps every old singleton's
selected slot occupied, so fresh constructors cannot change its projection
metadata. New singleton links follow from the package's reciprocal metadata. -/
theorem DeclarationAdditions.package_installer
    {terms before after declarations sourceImage}
    (source : InstallerInvariant terms before sourceImage)
    (closed : Needs.InstallerEntryConstructorClosure before)
    (effect : DeclarationAdditions before after declarations)
    (nameKeys : after.name_keys = before.name_keys)
    (displayNames : after.names = before.names)
    (readings : ∀ raw ∈ declarations, ∃ ci, DeclReads terms after raw ci)
    (package : PackageMetadata before declarations) :
    ∃ image, InstallerInvariant terms after image := by
  have growth : ReadingExtends terms terms before after :=
    ⟨.refl _, .refl _, by rw [nameKeys]; exact .refl _⟩
  have readable : ∀ handle raw, lookupDecl after handle = ok (some raw) →
      ∃ ci, DeclReads terms after raw ci := by
    intro handle raw found
    rcases effect.coverage handle raw found with old | ⟨member, _⟩
    · obtain ⟨ci, reading⟩ := environment_read_lookup source.reading old
      exact ⟨ci, reading.mono growth⟩
    · exact readings raw member
  have keys : ∀ handle raw, lookupDecl after handle = ok (some raw) → raw.name = handle := by
    intro handle raw found
    rcases effect.coverage handle raw found with old | ⟨_, key⟩
    · exact source.lookup.keys _ _ old
    · exact key
  obtain ⟨image, imageRead, coherent⟩ := declaration_image_exists
    (by simpa only [nameKeys] using source.lookup.nameStorage)
    source.lookup.nodeStorage source.lookup.levelStorage
    (effect.lookup_valid source.lookup.declarations)
    (by simpa only [displayNames] using source.lookup.displayStorage)
    (by simpa only [nameKeys] using environment_read_name_bound source.reading)
    keys (by simpa only [CNameReads, nameKeys] using source.lookup.names) readable
  have installed : ∀ raw ∈ declarations, MetadataGood after raw.name raw := by
    intro raw member
    apply (package raw member).mono
    intro handle declaration present
    rcases present with old | ⟨member, key⟩
    · exact effect.retains _ _ old
    · rw [← key]
      exact effect.present declaration member
  refine ⟨image, imageRead, coherent, ?_, ?_, ?_, ?_⟩
  · intro handle raw parent np nf found kind
    rcases effect.coverage handle raw found with old | ⟨member, key⟩
    · obtain ⟨p, ni, ctors, recursive, reflexive, nested, all, declared, pkind, included⟩ :=
        source.constructors _ _ _ _ _ old kind
      exact ⟨p, ni, ctors, recursive, reflexive, nested, all, effect.retains _ _ declared, pkind, included⟩
    · have links := installed raw member
      simpa only [MetadataGood, MetadataLinks, kind, key] using links
  · intro handle raw np ni nm minors rules k parent found kind
    rcases effect.coverage handle raw found with old | ⟨member, key⟩
    · obtain ⟨p, ctors, recursive, reflexive, nested, all, declared, pkind⟩ :=
        source.recursors _ _ _ _ _ _ _ _ _ old kind
      exact ⟨p, ctors, recursive, reflexive, nested, all, effect.retains _ _ declared, pkind⟩
    · have links := installed raw member
      simp only [MetadataGood, MetadataLinks, kind] at links
      exact links.1
  · intro handle raw np ni nm minors rules k parent found kind rule member
    rcases effect.coverage handle raw found with old | ⟨included, key⟩
    · obtain ⟨ctor, ctorParams, declared, ckind⟩ :=
        source.rules _ _ _ _ _ _ _ _ _ old kind rule member
      exact ⟨ctor, ctorParams, effect.retains _ _ declared, ckind⟩
    · have links := installed raw included
      simp only [MetadataGood, MetadataLinks, kind] at links
      exact links.2 rule member
  · apply projections_of_singleton_links imageRead coherent
    intro handle raw np ni ctors recursive reflexive nested all ctor cd parent params fields found kind singleton ctorFound ctorKind
    rcases effect.coverage handle raw found with old | ⟨member, key⟩
    · obtain ⟨original, originalFound⟩ := closed _ _ _ _ _ _ _ _ _ old kind ctor (by simp [singleton])
      have same := Option.some.inj (Result.ok_injective
        ((effect.retains _ _ originalFound).symm.trans ctorFound))
      subst original
      exact installer_singleton_constructor source old kind singleton originalFound ctorKind
    · have links := installed raw member
      simp only [MetadataGood, MetadataLinks, kind] at links
      obtain ⟨original, nf, originalFound, originalKind⟩ := links ctor (by simp [singleton])
      have same := Option.some.inj (Result.ok_injective (originalFound.symm.trans ctorFound))
      subst original
      rw [ctorKind] at originalKind
      cases originalKind
      exact ⟨key, rfl⟩

/-- The executed former and constructor installation phases construct their
complete installer image. Constructor parent checks and ordered former lists
supply the package links; Q's completed-entry closure protects old projections. -/
theorem declare_checked_constructors_installer
    {terms before withFormers constructorInput after inds ctors first blockNames recursive
      checkBefore checkAfter parameters levels result sourceNames reflexive sourceImage}
    (source : InstallerInvariant terms before.env sourceImage)
    (closed : Needs.InstallerEntryConstructorClosure before.env)
    (head : Slice.index_usize inds 0#usize = ok first)
    (formers : inductive.declare_checked_inductives before inds ctors blockNames recursive =
      ok (.Ok (), withFormers))
    (snapshot : constructorInput.env = withFormers.env)
    (checked : inductive.check_ctors checkBefore ctors inds parameters levels result sourceNames =
      ok (.Ok reflexive, checkAfter))
    (constructors : inductive.declare_constructors constructorInput ctors first.params =
      ok (.Ok (), after))
    (formerReadings : ∀ former ∈ inds.val, ∃ ci, DeclReads terms after.env
      (formerDeclaration first.params ⟨blockNames⟩ recursive former) ci)
    (constructorReadings : ∀ ctor ∈ ctors.val, ∃ ci,
      DeclReads terms after.env (constructorDeclaration first.params ctor) ci) :
    ∃ image, InstallerInvariant terms after.env image := by
  obtain ⟨formerEnvironment, formerFrame, formerTrace⟩ :=
    declare_checked_inductives_spec head formers
  obtain ⟨constructorEnvironment, constructorFrame, constructorTrace⟩ :=
    declare_constructors_spec constructors
  have firstTrace : Insertions before.env withFormers.env
      (inds.val.map (formerDeclaration first.params ⟨blockNames⟩ recursive)) := by
    simpa only [formerFrame] using formerTrace
  have lastTrace : Insertions withFormers.env after.env
      (ctors.val.map (constructorDeclaration first.params)) := by
    simpa only [constructorFrame, snapshot] using constructorTrace
  apply (firstTrace.append lastTrace).effect.package_installer source closed
    (firstTrace.append lastTrace).nameKeys (firstTrace.append lastTrace).displayNames
  · intro raw member
    rcases List.mem_append.mp member with member | member
    · obtain ⟨former, included, rfl⟩ := List.mem_map.mp member
      exact formerReadings former included
    · obtain ⟨ctor, included, rfl⟩ := List.mem_map.mp member
      exact constructorReadings ctor included
  · exact constructor_package_metadata _ _ _ _ _ _
      (checked_constructor_lists formers) (check_ctors_parents checked)

/-- Final structural matching supplies the known Nat names of constructors
retained from a provisional checkpoint. No display-rendering assumption is
needed at the checkpoint itself. -/
theorem retained_constructor_known_names {world names engine environment np} {ctors : List inductive.Ctor}
    (matching : StructuralWorldMatches world names engine)
    (installed : ∀ ctor ∈ ctors, lookupDecl engine.env ctor.d.name =
      ok (some (constructorDeclaration np ctor)))
    (growth : ArenaExtends environment.name_keys engine.env.name_keys) :
    ∀ ctor ∈ ctors,
      (CNameReads environment ctor.d.name ConLeche.natZeroName → world.known.nat_zero = some ctor.d.name) ∧
      (CNameReads environment ctor.d.name ConLeche.natSuccName → world.known.nat_succ = some ctor.d.name) := by
  intro ctor member
  obtain ⟨declaration, found, reading⟩ := matching.declaration_of_lookup
    (by simpa only [matching.environment] using installed ctor member)
  have kind : declaration.kind = .Constructor ctor.induct np ctor.fields := reading.kind
  obtain ⟨zero, succ⟩ := matching.natConstructors _ _ _ _ _ found kind
  have readingGrowth : ReadingExtends engine.t engine.t environment engine.env := ⟨.refl _, .refl _, growth⟩
  exact ⟨fun named => (zero (named.mono readingGrowth)).1, fun named => (succ (named.mono readingGrowth)).1⟩

/-- Constructor checking and the executed insertion propagate the complete
checker state. Field-count bounds are extracted from the same successful
constructor checks, and Q's entry closure is consumed by image construction. -/
theorem check_ctors_install_state
    {names before withFormers constructorInput after inds ctors first blockNames recursive
      checkBefore checkAfter parameters levels result sourceNames reflexive sourceImage}
    (core : ∀ world, Needs.EvaluatorCore world names) (readback : Needs.Readback names)
    (gate : Needs.NativeTermsFrame) (state : ConstructorState names checkBefore)
    (bounds : CheckerPhaseBounds state.ghost checkBefore.en.s)
    (source : InstallerInvariant checkBefore.en.t before.env sourceImage)
    (closed : Needs.InstallerEntryConstructorClosure before.env)
    (head : Slice.index_usize inds 0#usize = ok first)
    (formers : inductive.declare_checked_inductives before inds ctors blockNames recursive =
      ok (.Ok (), withFormers))
    (entryEnvironment : checkBefore.en.env = withFormers.env)
    (checked : inductive.check_ctors checkBefore ctors inds parameters levels result sourceNames =
      ok (.Ok reflexive, checkAfter))
    (snapshot : constructorInput.env = checkBefore.en.env)
    (constructors : inductive.declare_constructors constructorInput ctors first.params =
      ok (.Ok (), after))
    (sources : inductive.Ctor → ConLeche.Expr)
    (sourceReadings : ∀ ctor ∈ ctors.val,
      ExprReads checkBefore.en.t checkBefore.en.env noLocals ctor.d.ty (sources ctor))
    (parameterReadings : ∀ parameter ∈ parameters.val, ∃ expression,
      ExprReads checkBefore.en.t checkBefore.en.env (localTypes state.context) parameter expression)
    (formerReadings : ∀ former ∈ inds.val, ∃ ci, DeclReads checkBefore.en.t checkBefore.en.env
      (formerDeclaration first.params ⟨blockNames⟩ recursive former) ci)
    (constructorReadings : ∀ ctor ∈ ctors.val, ∃ ci,
      DeclReads checkBefore.en.t checkBefore.en.env (constructorDeclaration first.params ctor) ci)
    (constructorParameters : ∀ ctor ∈ ctors.val,
      List.Forall₂ (CNameReads checkBefore.en.env) ctor.d.params.val state.frame.params)
    (natNames : ∀ ctor ∈ ctors.val,
      (CNameReads after.env ctor.d.name ConLeche.natZeroName → state.world.known.nat_zero = some ctor.d.name) ∧
      (CNameReads after.env ctor.d.name ConLeche.natSuccName → state.world.known.nat_succ = some ctor.d.name)) :
    ∃ checkedState : ConstructorState names checkAfter, ConstructorStateExtension state checkedState ∧
      ∃ installedState : ConstructorState names {en := {checkAfter.en with env := after.env}},
        WorldExtends checkedState.world installedState.world ∧
        CheckerPhaseBounds installedState.ghost checkAfter.en.s ∧
        installedState.context = checkedState.context ∧
        installedState.frame = checkedState.frame ∧
        ∀ ctor ∈ ctors.val,
          Nonempty (CheckedConstructorType installedState.world state.frame.params ctor.d.ty) := by
  obtain ⟨_, _, counts⟩ := check_ctors_concrete_counts core readback gate state sources
    sourceReadings parameterReadings checked
  obtain ⟨current, growth, certificates⟩ := check_ctors_concrete_typing core readback gate state sources
    sourceReadings parameterReadings checked
  have source' := installer_terms_mono source
    (show ReadingExtends checkBefore.en.t checkAfter.en.t before.env before.env from
      ⟨arenaExtends_of_prefix growth.nodes, arenaExtends_of_prefix growth.levels, .refl _⟩)
    current.store.terms.nodes current.store.terms.levels.storage
  obtain ⟨environment, frame, trace⟩ := declare_constructors_spec constructors
  have targetReading : ReadingExtends checkBefore.en.t checkAfter.en.t checkBefore.en.env after.env :=
    ⟨growth.reading.nodes, growth.reading.levels, by
      have namesEq : after.env.name_keys = checkBefore.en.env.name_keys := by
        simpa only [frame, snapshot] using trace.nameKeys
      rw [namesEq]; exact .refl _⟩
  obtain ⟨image, invariant⟩ := declare_checked_constructors_installer source' closed head formers
    (snapshot.trans entryEnvironment) checked constructors
    (by intro former member; obtain ⟨ci, reading⟩ := formerReadings former member
        exact ⟨ci, reading.mono targetReading⟩)
    (by intro ctor member; obtain ⟨ci, reading⟩ := constructorReadings ctor member
        exact ⟨ci, reading.mono targetReading⟩)
  have trace' : Insertions checkAfter.en.env after.env
      (ctors.val.map (constructorDeclaration first.params)) := by
    simpa only [frame, snapshot, growth.environment] using trace
  obtain ⟨installed, extension, _, context, ghost, frame⟩ :=
    trace'.declaration_state current invariant (by
      intro raw member parent params count kind
      obtain ⟨ctor, included, rfl⟩ := List.mem_map.mp member
      cases kind
      exact (counts ctor included).choose_spec.2.2) (by
      intro raw member parent params count kind
      obtain ⟨ctor, included, rfl⟩ := List.mem_map.mp member
      cases kind
      simpa only [constructorDeclaration, growth.world.known] using natNames ctor included)
      (trace'.declarationUniverseSupport current.invariant.world current.invariant.syntaxStored
        fun raw member info reading => by
          obtain ⟨ctor, included, rfl⟩ := List.mem_map.mp member
          have parametersEq : info.params = state.frame.params :=
            forall₂_functional (r := CNameReads after.env) CNameReads.functional reading.params
              (List.Forall₂.imp (fun _ _ h => h.mono targetReading) (constructorParameters ctor included))
          obtain ⟨certificate⟩ := certificates ctor included
          refine ⟨⟨by rw [parametersEq, reading.ty]; exact certificate.toCheckedBody⟩, ?_, ?_⟩
          · intro value hints kind
            rw [reading.kind] at kind
            cases kind
          · intro np ni nm minors rules k parent kind
            rw [reading.kind] at kind
            cases kind)
  refine ⟨current, growth, installed, extension, ghost ▸ growth.bounds bounds, context, frame, ?_⟩
  have readingGrowth : ReadingExtends current.world.terms installed.world.terms
      current.world.environment installed.world.environment := by
    rw [← current.invariant.world.storage, ← installed.invariant.world.storage,
      ← current.invariant.world.environment, ← installed.invariant.world.environment]
    exact (trace'.extension checkAfter.en.t).toReadingExtends
  intro ctor member
  obtain ⟨certificate⟩ := certificates ctor member
  exact ⟨certificate.mono readingGrowth extension⟩

end Kernel.Proof.Inductive
