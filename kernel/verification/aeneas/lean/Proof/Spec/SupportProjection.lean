import Proof.Spec.FixedSupport

open ConLeche

namespace Kernel.Proof.ModelConstruction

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
    Native.PackageReading (singleConstructorImage family constructor parameters fields)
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

/-- A fixed source's family can be retained by `PackageReading` while its
first projection is hidden by a zero-field variant. The conclusion
holds for every appended support image, including the version extension. -/
theorem partialPackage_projection_obstruction (source : Env)
    (family constructor : ConstantVal) (parameters : Nat)
    (distinct : family.name ≠ constructor.name)
    (sourceFamily : source.find? family.name = some (.indInfo family
      { all := [family.name], nparams := parameters, ctors := [constructor.name] }))
    (sourceField : ∃ entry, source.findProj? family.name 0 = some entry) :
    Native.PackageReading (singleConstructorImage family constructor parameters 0)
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
