import Proof.Spec.SupportInterface

open ConLeche

namespace Kernel.Proof.ModelConstruction

private theorem bound_inductive_inv {a : ConstantInfo} {cv caps}
    (same : Native.BoundReadingEq a (.indInfo cv caps)) :
    ∃ actual, a = .indInfo actual caps := by
  have instantiated := same.2 (List.replicate a.toConstantVal.levelParams.length .zero)
    (by simp)
  cases a <;> simp only [Native.instantiateReading, Native.ReadingEq, Native.eraseHint,
    reduceCtorEq] at instantiated
  next actual actualCaps =>
    obtain ⟨_, rfl⟩ := ConstantInfo.indInfo.inj instantiated
    exact ⟨actual, rfl⟩

private theorem bound_constructor_inv {a : ConstantInfo} {cv np nf}
    (same : Native.BoundReadingEq a (.ctorInfo cv np nf)) :
    ∃ actual, a = .ctorInfo actual np nf := by
  have instantiated := same.2 (List.replicate a.toConstantVal.levelParams.length .zero)
    (by simp)
  cases a <;> simp only [Native.instantiateReading, Native.ReadingEq, Native.eraseHint,
    reduceCtorEq] at instantiated
  next actual actualParams actualFields =>
    obtain ⟨_, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj instantiated
    exact ⟨actual, rfl⟩

/-- Every available canonical projection comes from the resolved family and
its single resolved constructor, with the constructor's actual field bound. -/
private theorem canonical_projection_origin {image : Env}
    (tables : image.tables = Spec.projectionTables image.consts)
    (unique : ∀ c ∈ image.consts, ∀ d ∈ image.consts, c.name = d.name → c = d)
    {n i entry} (found : image.findProj? n i = some entry) :
    ∃ cv caps ctor constructor np nf,
      image.find? n = some (.indInfo cv caps) ∧ caps.ctors = [ctor] ∧
      image.find? ctor = some (.ctorInfo constructor np nf) ∧ i < nf := by
  unfold Env.findProj? at found
  cases tableFound : image.findTable? n with
  | none => simp [tableFound] at found
  | some table =>
    simp only [tableFound] at found
    split at found
    next fieldBound =>
      have tableLookup : image.tables.find? (fun table => table.structName == n) = some table := by
        unfold Env.findTable? at tableFound
        split at tableFound
        · exact tableFound
        · cases tableFound
      have tableName : table.structName = n := by simpa using List.find?_some tableLookup
      have tableMember := List.mem_of_find?_eq_some tableLookup
      rw [tables] at tableMember
      obtain ⟨ci, ciMember, produced⟩ := List.mem_filterMap.mp tableMember
      have ciName : ci.name = n := (Spec.projectionTable_name produced).symm.trans tableName
      have ciFound : image.find? n = some ci := by
        rw [← ciName]
        exact Spec.find_constant_of_mem ciMember (fun c hc => unique c hc ci ciMember)
      cases ci <;> simp only [Spec.projectionTable] at produced <;> try contradiction
      next cv caps =>
        split at produced <;> try contradiction
        next ctor ctors =>
          split at produced <;> try contradiction
          next constructor np nf constructorFound =>
            cases Option.some.inj produced
            exact ⟨cv, caps, ctor, constructor, np, nf, ciFound, ctors,
              constructorFound, fieldBound⟩
    next => cases found

/-- Matching a retained family and its retained constructor preserves every
available field position in the actual image's canonical tables. -/
theorem retainedSupportProjections_of_package {actual source members}
    (package : Native.PackageReading actual source members) {n}
    (member : n ∈ members) {i entry} (found : source.findProj? n i = some entry) :
    ∃ actualEntry, actual.findProj? n i = some actualEntry := by
  obtain ⟨t, e, reference, ids, reading, coherent, sourceReading, injective, _, _, _⟩ := package.closed
  obtain ⟨cv, caps, ctor, constructor, np, nf, sourceFamily, ctors, sourceCtor, fieldBound⟩ :=
    canonical_projection_origin sourceReading.projections (sourceReading.unique injective) found
  obtain ⟨a, b, actualFamily, sameSource, same⟩ := package.member member
  obtain rfl := Option.some.inj (sameSource.symm.trans sourceFamily)
  obtain ⟨actualCv, rfl⟩ := bound_inductive_inv same
  have ctorMember := package.constructor_mem member sourceFamily ctor (by simp [ctors])
  obtain ⟨a, b, actualCtor, sameSourceCtor, sameCtor⟩ := package.member ctorMember
  obtain rfl := Option.some.inj (sameSourceCtor.symm.trans sourceCtor)
  obtain ⟨actualConstructor, rfl⟩ := bound_constructor_inv sameCtor
  let table : ProjTable := {
    structName := actualCv.name
    levelParams := actualCv.levelParams
    numParams := caps.nparams
    ctor := ctor
    numFields := nf
    structSort := .zero
    bodies := #[]
    guards := [] }
  have produced : Spec.projectionTable actual.consts (.indInfo actualCv caps) = some table := by
    simp only [Spec.projectionTable, ctors]
    rw [show actual.consts.find? (fun ci => ci.name == ctor) =
      some (.ctorInfo actualConstructor np nf) from actualCtor]
  have familyMember := Env.find?_mem actualFamily
  have tables : actual.tables = Spec.projectionTables actual.consts := by cases reading; rfl
  have tableUnique : ∀ other ∈ actual.tables, other.structName = table.structName → other = table := by
    intro other otherMember sameName
    rw [tables] at otherMember
    obtain ⟨ci, ciMember, otherProduced⟩ := List.mem_filterMap.mp otherMember
    have ciEq := coherent.unique ci ciMember (.indInfo actualCv caps) familyMember
      ((Spec.projectionTable_name otherProduced).symm.trans sameName)
    rw [ciEq, produced] at otherProduced
    exact Option.some.inj otherProduced.symm
  have tableMember : table ∈ actual.tables := by
    rw [tables]
    exact List.mem_filterMap.mpr ⟨_, familyMember, produced⟩
  have named : actualCv.name = n := Env.find?_name actualFamily
  have visible : (actual.find? table.structName).isSome = true := by
    change (actual.find? actualCv.name).isSome = true
    simp [named, actualFamily]
  have projection := reading.projection_lookup tableMember visible tableUnique i
  rw [ite_eq_left fieldBound] at projection
  rw [← named]
  exact ⟨_, projection⟩

private theorem canonical_tables_absent {actual : Env}
    (tables : actual.tables = Spec.projectionTables actual.consts) {n}
    (absent : actual.find? n = none) :
    actual.tables.find? (fun table => table.structName == n) = none := by
  apply List.find?_eq_none.mpr
  intro table member
  rw [tables] at member
  obtain ⟨ci, ciMember, produced⟩ := List.mem_filterMap.mp member
  have noConstant := List.find?_eq_none.mp absent ci ciMember
  simpa only [Spec.projectionTable_name produced] using noConstant

private theorem support_projection_fresh {actual support : Env} {n i entry}
    (absent : actual.find? n = none)
    (noTable : actual.tables.find? (fun table => table.structName == n) = none)
    (found : support.findProj? n i = some entry) :
    (Native.supportExtension actual support).findProj? n i = some entry := by
  unfold Env.findProj? Env.findTable? at found ⊢
  cases declared : support.find? n with
  | none => simp [declared] at found
  | some ci =>
    have extended := Native.supportExtension_find_missing absent declared
    simp only [declared, Option.isSome_some, ↓reduceIte] at found
    rw [extended]
    simpa only [Option.isSome_some, ↓reduceIte, Native.supportExtension,
      List.find?_append, noTable, Option.none_or] using found

/-- A closed checked package preserves all placed source field positions.
Retained families keep their checked constructors; fresh families expose the
renamed source table without interference from canonical actual tables. -/
theorem placedSupportProjections_of_package {version : Native.ReferenceVersion}
    (pins : Native.VersionReading version) {actual members}
    (package : Native.PackageReading actual pins.image members) :
    PlacedSupportProjections actual pins.image
      (Native.versionSupportExtension pins actual members) members := by
  intro n i entry found
  by_cases retained : n ∈ members
  · obtain ⟨actualEntry, actualFound⟩ := retainedSupportProjections_of_package package retained found
    rw [Native.versionSupportPlacement, Native.supportPlacement_kept _ _ retained]
    exact ⟨actualEntry, (Native.supportExtension_lookups _ _).projections _ _ _ actualFound⟩
  · obtain ⟨copied, renamed⟩ := Native.renameSupportEnv_findProj
      (Native.versionSupportPlacement actual members) (Native.supportPlacement_injective _ members) found
    have absent : actual.find? (Native.versionSupportPlacement actual members n) = none := by
      have fresh := Native.supportPlacement_fresh (actual.consts.map ConstantInfo.name) members retained
      apply List.find?_eq_none.mpr
      intro ci member named
      exact fresh (List.mem_map.mpr ⟨ci, member, by simpa only [Native.versionSupportPlacement, beq_iff_eq] using named⟩)
    obtain ⟨t, e, reference, ids, reading, _⟩ := package.closed
    have tables : actual.tables = Spec.projectionTables actual.consts := by cases reading; rfl
    exact ⟨copied, support_projection_fresh absent (canonical_tables_absent tables absent) renamed⟩

/-- A single-constructor family's canonical reading with the supplied number
of constructor fields. Its family declaration does not encode that count. -/
def singleConstructorImage (family constructor : ConstantVal) (parameters fields : Nat) : Env :=
  let constants := [ConstantInfo.indInfo family
    { all := [family.name], nparams := parameters, ctors := [constructor.name] },
    ConstantInfo.ctorInfo constructor parameters fields]
  ⟨constants, Spec.projectionTables constants⟩

/-- Family declarations can match without matching their constructors, even
when both images have canonical projection tables and unique constant names. -/
theorem singleConstructorImage_family_matches (family constructor otherConstructor : ConstantVal)
    (parameters fields otherFields : Nat) (sameName : constructor.name = otherConstructor.name) :
    Native.DeclarationsMatch (singleConstructorImage family constructor parameters fields)
      (singleConstructorImage family otherConstructor parameters otherFields) [family.name] := by
  intro n member
  obtain rfl := List.mem_singleton.mp member
  refine ⟨.indInfo family { all := [family.name], nparams := parameters, ctors := [constructor.name] },
    .indInfo family { all := [family.name], nparams := parameters, ctors := [otherConstructor.name] },
    ?_, ?_, ?_⟩
  · simp [singleConstructorImage, Env.find?, ConstantInfo.name, ConstantInfo.toConstantVal]
  · simp [singleConstructorImage, Env.find?, ConstantInfo.name, ConstantInfo.toConstantVal]
  · rw [sameName]
    exact Native.BoundReadingEq.refl _

/-- A zero-field actual table hides the copied source table at the same
family name, irrespective of the appended support declarations. -/
theorem singleConstructorImage_zero_fields (family constructor : ConstantVal)
    (parameters : Nat) (distinct : family.name ≠ constructor.name) (support : Env) (i : Nat) :
    (Native.supportExtension (singleConstructorImage family constructor parameters 0)
      support).findProj? family.name i = none := by
  simp [Native.supportExtension, singleConstructorImage, Spec.projectionTables,
    Spec.projectionTable, Env.findProj?, Env.findTable?, Env.find?, ConstantInfo.name,
    ConstantInfo.toConstantVal, distinct]

/-- A source with two fields exposes its first projection in its canonical
table, independently of the constructor's erased signature. -/
theorem singleConstructorImage_two_fields (family constructor : ConstantVal)
    (parameters : Nat) (distinct : family.name ≠ constructor.name) :
    ∃ entry, (singleConstructorImage family constructor parameters 2).findProj? family.name 0 =
      some entry := by
  simp [singleConstructorImage, Spec.projectionTables, Spec.projectionTable,
    Env.findProj?, Env.findTable?, Env.find?, ConstantInfo.name, ConstantInfo.toConstantVal,
    distinct]

/-- Matching a family alone cannot establish placed projection availability.
Its actual zero-field constructor and the source's two-field constructor need
not match; actual table precedence then excludes the source's first field. -/
theorem singleConstructorImage_not_placed (family constructor otherConstructor : ConstantVal)
    (parameters : Nat) (distinct : family.name ≠ constructor.name)
    (sameName : constructor.name = otherConstructor.name) (support : Env) :
    ¬ PlacedSupportProjections (singleConstructorImage family constructor parameters 0)
      (singleConstructorImage family otherConstructor parameters 2)
      (Native.supportExtension (singleConstructorImage family constructor parameters 0) support)
      [family.name] := by
  intro projections
  obtain ⟨entry, found⟩ := singleConstructorImage_two_fields family otherConstructor parameters
    (sameName ▸ distinct)
  obtain ⟨copied, present⟩ := projections family.name 0 entry found
  rw [Native.versionSupportPlacement, Native.supportPlacement_kept _ _ (by simp)] at present
  rw [singleConstructorImage_zero_fields family constructor parameters distinct support] at present
  cases present

/-- A fixed source's family can be retained by `DeclarationsMatch` while its
first projection is hidden by a zero-field variant. The conclusion
holds for every appended support image, including the version extension. -/
theorem partialPackage_projection_obstruction (source : Env)
    (family constructor : ConstantVal) (parameters : Nat)
    (distinct : family.name ≠ constructor.name)
    (sourceFamily : source.find? family.name = some (.indInfo family
      { all := [family.name], nparams := parameters, ctors := [constructor.name] }))
    (sourceField : ∃ entry, source.findProj? family.name 0 = some entry) :
    Native.DeclarationsMatch (singleConstructorImage family constructor parameters 0)
      source [family.name] ∧
    ∀ support, ¬ PlacedSupportProjections (singleConstructorImage family constructor parameters 0)
      source (Native.supportExtension (singleConstructorImage family constructor parameters 0) support)
      [family.name] := by
  constructor
  · intro n member
    obtain rfl := List.mem_singleton.mp member
    refine ⟨_, _, ?_, sourceFamily, Native.BoundReadingEq.refl _⟩
    simp [singleConstructorImage, Env.find?, ConstantInfo.name, ConstantInfo.toConstantVal]
  · intro support projections
    obtain ⟨entry, found⟩ := sourceField
    obtain ⟨copied, present⟩ := projections family.name 0 entry found
    rw [Native.versionSupportPlacement, Native.supportPlacement_kept _ _ (by simp)] at present
    rw [singleConstructorImage_zero_fields family constructor parameters distinct support] at present
    cases present

end Kernel.Proof.ModelConstruction
