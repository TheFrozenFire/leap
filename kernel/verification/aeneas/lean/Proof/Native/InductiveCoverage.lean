module

public import Proof.Spec.InstalledInductiveModel

@[expose] public section

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction

universe v
variable {V : Type v} [SetTheory V]

/-- Clean support for a supplied constructor exposure: every stored family
that lists one of these constructor names is clean. This is a premise from
clean derivation provenance at the exposure, independent of block-model
construction and of unconditional reserved-name pins. -/
def ConstructorOwnersClean (image : Env) (clean : Name → Prop) (constructors : List Name) : Prop :=
  ∀ n cv caps, image.find? n = some (.indInfo cv caps) →
    (∃ a ∈ constructors, a ∈ caps.ctors) → clean n

namespace BlockDeclarationKey

/-- The block's semantic field telescope has exactly the field count in
the stored constructor declaration. -/
theorem fields_length {image checked : Env} {acval : Name → (Name → Nat) → ConLeche.Term.Term}
    {data : Model.BlockData V} (key : BlockDeclarationKey (image := image) (checked := checked) acval data)
    {i j ctor} (hi : i < data.N) (hj : (data.ctorsM i)[j]? = some ctor)
    (φ : Name → Nat) : ((data.Fss i φ).getD j []).length = ctor.2 := by
  obtain ⟨facts⟩ := (key.constructors i hi j ctor hj).2
  rw [Model.BlockData.Fss, Model.BlockData.cds,
    Model.fssOfR_fixCtorDataList_getD hj, List.length_drop, facts.len]
  omega

end BlockDeclarationKey

namespace InstalledInductiveModel

/-- The head of a constructor's stored residual identifies the family that
lists it. The declaration key retains the raw constructor's result even
though the denotation image does not retain its parent handle. -/
theorem constructor_owner
    {image : Env} {clean : Name → Prop} {cval : Name → (Name → Nat) → V}
    (installed : InstalledInductiveModel image clean cval)
    {n a result : Name} {cv cvA : ConstantVal} {caps : IndCaps} {np nf : Nat}
    (hind : image.find? n = some (.indInfo cv caps)) (cleanName : clean n) (ha : a ∈ caps.ctors)
    (hca : image.find? a = some (.ctorInfo cvA np nf)) (hp : cvA.levelParams = [])
    {domains : List Expr} (ht : cvA.type.stripPis (np + nf) = some (domains, .const result []))
    (resultInductive : ∃ cv caps, image.find? result = some (.indInfo cv caps)) :
    n = result := by
  obtain ⟨data, _, hmem, _, key, _⟩ := installed.coverage n cv caps hind cleanName
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  have member : i < data.k := by rw [key.members]; exact (List.getElem?_eq_some_iff.mp hi).1
  have component : i < data.N := by simp only [Model.BlockData.N]; omega
  have hname : data.memberName i = n := by
    simp [Model.BlockData.memberName, List.getD_eq_getElem?_getD, hi]
  obtain ⟨cv', caps', lookup, _, _, constructors, _⟩ := key.formers i member
  rw [hname, hind] at lookup
  cases Option.some.inj lookup
  obtain ⟨ctor, hctor, hctorName⟩ := List.mem_map.mp (constructors ▸ ha)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hctor
  have facts := key.constructors i component j ctor hj
  have lookup := installed.enrichment.symm.constructor facts.1
  rw [hctorName, hca] at lookup
  obtain ⟨cvEq, parameters, fields⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj lookup)
  obtain ⟨reading⟩ := facts.2
  apply hname ▸ reading.recorded.rigidResult domains result
  · exact cvEq ▸ hp
  · simpa only [← cvEq, ← parameters, ← fields] using ht
  · obtain ⟨cvR, capsR, found⟩ := resultInductive
    obtain ⟨stored, lookup, skeleton⟩ := installed.enrichment.symm.signature found
    have erased := installed.enrichment.constants result
    rw [lookup, found] at erased
    cases stored <;> simp only [Option.map_some, Native.certificateSkeleton, Option.some.injEq, reduceCtorEq] at erased
    exact ⟨_, _, lookup⟩


/-- A parameter-free fieldless constructor's stored result type identifies
the family that lists it. The declaration-keyed constructor facts retain this
owner even though the denotation image of a constructor erases its raw parent
handle. -/
theorem fieldless_owner {image : Env} {clean : Name → Prop} {cval : Name → (Name → Nat) → V}
    (installed : InstalledInductiveModel image clean cval)
    {n a result : Name} {cv cvA : ConstantVal} {caps : IndCaps}
    (hind : image.find? n = some (.indInfo cv caps)) (cleanName : clean n) (ha : a ∈ caps.ctors)
    (hca : image.find? a = some (.ctorInfo cvA 0 0)) (hp : cvA.levelParams = [])
    (ht : cvA.type = .const result [])
    (resultInductive : ∃ cv caps, image.find? result = some (.indInfo cv caps)) : n = result := by
  obtain ⟨data, _, hmem, _, key, _⟩ := installed.coverage n cv caps hind cleanName
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  have member : i < data.k := by rw [key.members]; exact (List.getElem?_eq_some_iff.mp hi).1
  have component : i < data.N := by simp only [Model.BlockData.N]; omega
  have hname : data.memberName i = n := by
    simp [Model.BlockData.memberName, List.getD_eq_getElem?_getD, hi]
  obtain ⟨cv', caps', lookup, _, _, constructors, _⟩ := key.formers i member
  rw [hname, hind] at lookup
  cases Option.some.inj lookup
  obtain ⟨ctor, hctor, hctorName⟩ := List.mem_map.mp (constructors ▸ ha)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hctor
  have facts := key.constructors i component j ctor hj
  have lookup := installed.enrichment.symm.constructor facts.1
  rw [hctorName, hca] at lookup
  obtain ⟨cvEq, parameters, fields⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj lookup)
  obtain ⟨reading⟩ := facts.2
  apply hname ▸ reading.recorded.rigidResult [] result
  · exact cvEq ▸ hp
  · rw [← cvEq, ← parameters, ← fields]
    simpa [Expr.stripPis] using ht
  · obtain ⟨cvR, capsR, found⟩ := resultInductive
    obtain ⟨stored, lookup, skeleton⟩ := installed.enrichment.symm.signature found
    have erased := installed.enrichment.constants result
    rw [lookup, found] at erased
    cases stored <;> simp only [Option.map_some, Native.certificateSkeleton, Option.some.injEq, reduceCtorEq] at erased
    exact ⟨_, _, lookup⟩

/-- A fieldless constructor without parameters denotes its block's injection
at the declared empty spine, through the constructed constant valuation. -/
theorem fieldless_value {image : Env} {clean : Name → Prop} {cval : Name → (Name → Nat) → V}
    (installed : InstalledInductiveModel image clean cval)
    {data : Model.BlockData V} (key : BlockDeclarationKey (image := image) (checked := installed.checked) installed.acval data)
    (block : BlockModelAtValuation cval data.memberNames data)
    (hp : data.nP = 0) {i j ctor} (hi : i < data.N)
    (hj : (data.ctorsM i)[j]? = some ctor) (hf : ctor.2 = 0) (φ : Name → Nat) :
    cval ctor.1.name φ = data.inj φ i j [] := by
  have fields : (data.Fss i φ).getD j [] = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [key.fields_length hi hj, hf]
  have parameters : data.params φ = [] := by simp [Model.BlockData.params, hp]
  have value := block.ctor i hi j ctor hj φ (fun _ => pt) [] []
    (by rw [parameters]; trivial) (by rw [fields]; trivial)
  simpa only [List.nil_append, List.foldl_nil] using value

/-- Distinct fieldless constructors of one Type-valued block have distinct
meanings. Coverage provides the block law; the declaration key supplies the
arities required by its constructor injection law. -/
theorem fieldless_injective {image : Env} {clean : Name → Prop} {cval : Name → (Name → Nat) → V}
    (installed : InstalledInductiveModel image clean cval)
    {data : Model.BlockData V} (key : BlockDeclarationKey (image := image) (checked := installed.checked) installed.acval data)
    (block : BlockModelAtValuation cval data.memberNames data)
    (hp : data.nP = 0) {i j j' : Nat} {ctor ctor' : ConstantVal × Nat} (hi : i < data.N)
    (hj : (data.ctorsM i)[j]? = some ctor)
    (hj' : (data.ctorsM i)[j']? = some ctor')
    (hf : ctor.2 = 0) (hf' : ctor'.2 = 0) (φ : Name → Nat)
    (ht : data.w φ ≠ 0) (he : cval ctor.1.name φ = cval ctor'.1.name φ) :
    j = j' ∧ ctor.1.name = ctor'.1.name := by
  rw [installed.fieldless_value key block hp hi hj hf,
    installed.fieldless_value key block hp hi hj' hf'] at he
  have indices := (block.mkInj φ ht i hi j [] j' []
    (List.getElem?_eq_some_iff.mp hj).1 (List.getElem?_eq_some_iff.mp hj').1
    (by simp only [List.length_nil]; rw [key.fields_length hi hj, hf])
    (by simp only [List.length_nil]; rw [key.fields_length hi hj', hf']) he).1
  refine ⟨indices, ?_⟩
  subst j'
  cases Option.some.inj (hj.symm.trans hj')
  rfl

/-- Coverage separates the fieldless constructors of a stored, parameter-free
singleton block in `Type`. The premises are declaration syntax, so matching
the pinned Boolean package supplies them without a Boolean-specific model
assumption. -/
theorem fieldless_names_injective {image : Env} {clean : Name → Prop} {cval : Name → (Name → Nat) → V}
    (installed : InstalledInductiveModel image clean cval)
    {n a b : Name} {cv cvA cvB : ConstantVal} {caps : IndCaps}
    (hind : image.find? n = some (.indInfo cv caps)) (cleanName : clean n) (hall : caps.all = [n])
    (hp : caps.nparams = 0) (ht : cv.type = .sort (.succ .zero))
    (ha : a ∈ caps.ctors) (hb : b ∈ caps.ctors)
    (hca : image.find? a = some (.ctorInfo cvA 0 0))
    (hcb : image.find? b = some (.ctorInfo cvB 0 0))
    (φ : Name → Nat) (he : cval a φ = cval b φ) : a = b := by
  obtain ⟨data, _, _, hnames, key, block⟩ := installed.coverage n cv caps hind cleanName
  have names : data.memberNames = [n] := hnames.trans hall
  have size : data.k = 1 := by rw [key.members, names]; rfl
  have member : 0 < data.k := by omega
  have component : 0 < data.N := by simp only [Model.BlockData.N]; omega
  obtain ⟨cv', caps', lookup, _, params, constructors, telescope, former⟩ :=
    key.formers 0 member
  have hname : data.memberName 0 = n := by simp [Model.BlockData.memberName, names]
  rw [hname, hind] at lookup
  cases Option.some.inj lookup
  have parameters : data.nP = 0 := params.symm.trans hp
  have sort := (telescope.rigidSort (.succ .zero) ht).2.2
  obtain ⟨ctor, hctor, hctorName⟩ := List.mem_map.mp (constructors ▸ ha)
  obtain ⟨ctor', hctor', hctorName'⟩ := List.mem_map.mp (constructors ▸ hb)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hctor
  obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.mp hctor'
  have fields : ctor.2 = 0 := by
    have lookup := installed.enrichment.symm.constructor (key.constructors 0 component j ctor hj).1
    rw [hctorName, hca] at lookup
    exact (ConstantInfo.ctorInfo.inj (Option.some.inj lookup)).2.2.symm
  have fields' : ctor'.2 = 0 := by
    have lookup := installed.enrichment.symm.constructor (key.constructors 0 component j' ctor' hj').1
    rw [hctorName', hcb] at lookup
    exact (ConstantInfo.ctorInfo.inj (Option.some.inj lookup)).2.2.symm
  have same := installed.fieldless_injective key block parameters component hj hj' fields fields' φ
    (by simpa only [Model.BlockData.w, Level.eval] using (show data.resSort.eval φ ≠ 0 from fun zero => by simpa [zero, Level.eval] using sort φ))
    (by simpa only [hctorName, hctorName'] using he)
  simpa only [hctorName, hctorName'] using same.2

end InstalledInductiveModel

end Kernel.Proof.ModelConstruction
