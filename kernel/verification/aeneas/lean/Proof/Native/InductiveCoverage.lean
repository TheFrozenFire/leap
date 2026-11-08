module

public import ConLeche.Model.Inductives.BlockRep
public import Proof.Native.CertificateReading

@[expose] public section

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.Native

universe v
variable {V : Type v} [SetTheory V]

/-- A block representation keyed by its stored declarations. Member order,
mutual package, parameter count, constructor order, constructor signatures and
field counts come from the actual image. The former's telescope and result
sort, and each constructor's field readings, belong to those declarations. -/
structure BlockDeclarationKey {image checked : Env} (model : Model.EnvModel V checked)
    (data : Model.BlockData V) : Prop where
  members : data.k = data.memberNames.length
  formers : ∀ i, i < data.k → ∃ cv caps,
    image.find? (data.memberName i) = some (.indInfo cv caps) ∧
    caps.all = data.memberNames ∧ caps.nparams = data.nP ∧
    (data.ctorsM i).map (fun ctor => ctor.1.name) = caps.ctors ∧
    (∃ domains, cv.type.stripPis (data.nP + data.nIdxAt i) = some (domains, .sort data.resSort)) ∧
    ∀ φ, Verify.denote model.acval checked φ 0 cv.type =
      some (Semantics.mkPisAV (data.ppsM i φ) (.sort (data.w φ)))
  constructors : ∀ i, i < data.N → ∀ j ctor,
    (data.ctorsM i)[j]? = some ctor →
    Model.BlockCtorFacts model data ctor.1.levelParams i j ctor

/-- The installed inductive part of an accepted-history interpretation.
The list records least-fixed-point blocks, and coverage supplies the checked
`BlockModelAt` for every stored inductive declaration, keyed by its full
mutual block and constructor declarations. The valuation is exactly the
constructed `cval`, so these laws constrain the interpretation used by the
semantic theorem. It imposes no membership obligation on unclean axioms. -/
structure InstalledInductiveModel (image : Env)
    (cval : Name → (Name → Nat) → V) where
  /-- The interpretation carries the installer's evaluator metadata on a
  carrier with exactly the actual declaration skeleton. The raw denotation
  image does not assert con-leche's evaluator capabilities. -/
  checked : Env
  enrichment : CertificateEnrichment image checked
  model : Model.EnvModel V checked
  frame : Nat → V
  lfpBlocks : List (Model.LfpDatum V)
  agrees : ∀ n φ, cval n φ = Semantics.interp V frame (model.acval n φ)
  /-- Every inductive block installed in the accepted history is recorded.
  Complete environment/history reading identifies the stored declarations
  with that history; the key retains the actual signatures and constructor
  arities. The model-construction package establishes this at every inductive
  installation and preserves it through subsequent installations. Its laws
  support iota for every block, including the blocks checked by native
  authorization. -/
  coverage : ∀ n cv caps, image.find? n = some (.indInfo cv caps) →
    ∃ data : Model.BlockData V, data.toLfp ∈ lfpBlocks ∧
      n ∈ data.memberNames ∧ data.memberNames = caps.all ∧
      BlockDeclarationKey (image := image) model data ∧ Model.BlockModelAt model data.memberNames data

namespace BlockDeclarationKey

/-- The block's semantic field telescope has exactly the field count in
the stored constructor declaration. -/
theorem fields_length {image checked : Env} {model : Model.EnvModel V checked}
    {data : Model.BlockData V} (key : BlockDeclarationKey (image := image) model data)
    {i j ctor} (hi : i < data.N) (hj : (data.ctorsM i)[j]? = some ctor)
    (φ : Name → Nat) : ((data.Fss i φ).getD j []).length = ctor.2 := by
  have facts := (key.constructors i hi j ctor hj).2.2
  rw [Model.BlockData.Fss, Model.BlockData.cds,
    Model.fssOfR_fixCtorDataList_getD hj, List.length_drop, facts.len]
  omega

end BlockDeclarationKey

namespace InstalledInductiveModel

/-- A parameter-free fieldless constructor's stored result type identifies
the family that lists it. The declaration-keyed constructor facts retain this
owner even though the denotation image of a constructor erases its raw parent
handle. -/
theorem fieldless_owner {image : Env} {cval : Name → (Name → Nat) → V}
    (installed : InstalledInductiveModel image cval)
    {n a result : Name} {cv cvA : ConstantVal} {caps : IndCaps}
    (hind : image.find? n = some (.indInfo cv caps)) (ha : a ∈ caps.ctors)
    (hca : image.find? a = some (.ctorInfo cvA 0 0)) (hp : cvA.levelParams = [])
    (ht : cvA.type = .const result []) : n = result := by
  obtain ⟨data, _, hmem, _, key, _⟩ := installed.coverage n cv caps hind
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
  obtain ⟨domains, indices, residual, _⟩ := facts.2.2.resid
  rw [← cvEq, ← parameters, ← fields, hp, ht] at residual
  simp only [Nat.zero_add, Expr.stripPis] at residual
  have head := congrArg (fun pair : List Expr × Expr => pair.2.getAppFn)
    (Option.some.inj residual)
  have same : Expr.const result [] = Expr.const n [] := by
    simpa [Expr.getAppFn_mkAppN, Expr.getAppFn, hname] using head
  exact (Expr.const.inj same).1.symm

/-- A fieldless constructor without parameters denotes its block's injection
at the declared empty spine, through the constructed constant valuation. -/
theorem fieldless_value {image : Env} {cval : Name → (Name → Nat) → V}
    (installed : InstalledInductiveModel image cval)
    {data : Model.BlockData V} (key : BlockDeclarationKey (image := image) installed.model data)
    (block : Model.BlockModelAt installed.model data.memberNames data)
    (hp : data.nP = 0) {i j ctor} (hi : i < data.N)
    (hj : (data.ctorsM i)[j]? = some ctor) (hf : ctor.2 = 0) (φ : Name → Nat) :
    cval ctor.1.name φ = data.inj φ i j [] := by
  have fields : (data.Fss i φ).getD j [] = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [key.fields_length hi hj, hf]
  have parameters : data.params φ = [] := by simp [Model.BlockData.params, hp]
  have value := block.ctor i hi j ctor hj φ installed.frame [] []
    (by rw [parameters]; trivial) (by rw [fields]; trivial)
  simpa only [List.nil_append, List.foldl_nil, installed.agrees] using value

/-- Distinct fieldless constructors of one Type-valued block have distinct
meanings. Coverage provides the block law; the declaration key supplies the
arities required by its constructor injection law. -/
theorem fieldless_injective {image : Env} {cval : Name → (Name → Nat) → V}
    (installed : InstalledInductiveModel image cval)
    {data : Model.BlockData V} (key : BlockDeclarationKey (image := image) installed.model data)
    (block : Model.BlockModelAt installed.model data.memberNames data)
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
theorem fieldless_names_injective {image : Env} {cval : Name → (Name → Nat) → V}
    (installed : InstalledInductiveModel image cval)
    {n a b : Name} {cv cvA cvB : ConstantVal} {caps : IndCaps}
    (hind : image.find? n = some (.indInfo cv caps)) (hall : caps.all = [n])
    (hp : caps.nparams = 0) (ht : cv.type = .sort (.succ .zero))
    (ha : a ∈ caps.ctors) (hb : b ∈ caps.ctors)
    (hca : image.find? a = some (.ctorInfo cvA 0 0))
    (hcb : image.find? b = some (.ctorInfo cvB 0 0))
    (φ : Name → Nat) (he : cval a φ = cval b φ) : a = b := by
  obtain ⟨data, _, _, hnames, key, block⟩ := installed.coverage n cv caps hind
  have names : data.memberNames = [n] := hnames.trans hall
  have size : data.k = 1 := by rw [key.members, names]; rfl
  have member : 0 < data.k := by omega
  have component : 0 < data.N := by simp only [Model.BlockData.N]; omega
  obtain ⟨cv', caps', lookup, _, params, constructors, ⟨domains, former⟩, _⟩ :=
    key.formers 0 member
  have hname : data.memberName 0 = n := by simp [Model.BlockData.memberName, names]
  rw [hname, hind] at lookup
  cases Option.some.inj lookup
  have parameters : data.nP = 0 := params.symm.trans hp
  have sort : data.resSort = .succ .zero := by
    rw [ht, parameters, Nat.zero_add] at former
    cases hi : data.nIdxAt 0 with
    | zero =>
      have equation : domains = [] ∧ data.resSort = .succ .zero := by
        simpa [hi, Expr.stripPis] using former.symm
      exact equation.2
    | succ i => simp [hi, Expr.stripPis] at former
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
    (by simp [Model.BlockData.w, sort, Level.eval])
    (by simpa only [hctorName, hctorName'] using he)
  simpa only [hctorName, hctorName'] using same.2

end InstalledInductiveModel

end Kernel.Proof.Native
