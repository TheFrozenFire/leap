import Proof.Native.BooleanResults
import Proof.Native.PackageSafety

open Aeneas Aeneas.Std Result ConLeche
namespace Kernel.Proof.Native
open Nbe

/-- Successful native authorization fixes the complete operation signature.
The type is syntactically the binary Nat signature, with Bool codomain for
comparisons. Universe parameters are empty, so bound-name transport is exact. -/
theorem authorized_operation_signature {V : Type v} {W : World} {R : Reading V}
    (pins : ∀ version, SuccessfulLoaderCertificate version)
    (ha : Reader.NamesCoherent R.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    (rendered : Reader.NamesRendered R.env)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image)
    (gate : ∀ n, W.authorized n → native.authorized R.t R.env n = ok true)
    {n op} (authorized : W.authorized n) (operation : W.natOp n = some op) :
    ∃ ci, R.image.find? (operationName op) = some ci ∧
      ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type = nativeOperationType op := by
  obtain ⟨version, reference, loaded, matched⟩ := authorized_version (gate n authorized)
  let pin := (pins version).reading loaded
  have coherent := reference_load_names_coherent version.source_readable loaded
  obtain ⟨ids, checked, package, member⟩ :=
    matches_operation_package matched ha coherent hd rendered operation hr hw pin.reads pin.groups
  obtain ⟨actual, expected, actualFound, expectedFound, equal⟩ := package.declarations _ member
  obtain ⟨parameters, signature⟩ := (pins version).operationTypes op expected expectedFound
  have same := (equal.parameter_free parameters).signature
  exact ⟨actual, actualFound, by rw [same]; exact parameters, by rw [same]; exact signature⟩

/-- A complete raw declaration reading retains its exact source signature. -/
theorem declaration_signature_reading {t environment raw ci}
    (reading : Spec.DeclReads t environment raw ci) :
    Spec.ConstantValReads t environment raw ci.toConstantVal := by
  cases reading with
  | decl signature kind =>
    rw [kindReads_signature kind]
    exact signature

/-- A declaration's exact image type is its current world's raw type reading.
The declaration lookup and stored metadata agree with the installed image. -/
theorem world_signature_reading {W : World} {names engine image n declaration nm ci}
    (world : WorldMatches W names engine)
    (reading : Spec.EnvironmentReads engine.t engine.env image)
    (lookup : Spec.LookupCoherent engine.t engine.env image)
    (declared : W.decl n = some declaration)
    (named : Spec.CNameReads engine.env n nm) (found : image.find? nm = some ci) :
    Spec.ExprReads W.terms W.environment Spec.noLocals declaration.ty ci.toConstantVal.type := by
  obtain ⟨raw, located, source⟩ := (reading.lookup_iff lookup named).mp found
  rcases world.decls n with ⟨raw', info, located', installed, metadata⟩ | ⟨_, absent⟩
  · cases Option.some.inj (Result.ok_injective (located'.symm.trans located))
    cases Option.some.inj (installed.symm.trans declared)
    have signature := (declaration_signature_reading source).type
    simpa only [← world.storage, ← world.environment, metadata.ty] using signature
  · rw [declared] at absent
    cases absent

/-- A present raw declaration has its current evaluator metadata at the same handle. -/
theorem world_declared_of_lookup {W : World} {names engine handle raw}
    (world : WorldMatches W names engine)
    (located : Spec.lookupDecl engine.env handle = ok (some raw)) :
    ∃ declaration, W.decl handle = some declaration ∧ DeclInfoReads engine.env raw declaration := by
  rcases world.decls handle with ⟨other, declaration, located', declared, metadata⟩ | ⟨missing, _⟩
  · cases Option.some.inj (Result.ok_injective (located'.symm.trans located))
    exact ⟨declaration, declared, metadata⟩
  · cases Result.ok_injective (missing.symm.trans located)

/-- Every source constant present in the installed image has a current declaration. -/
theorem world_declared_of_image {W : World} {names engine image handle nm ci}
    (world : WorldMatches W names engine)
    (reading : Spec.EnvironmentReads engine.t engine.env image)
    (lookup : Spec.LookupCoherent engine.t engine.env image)
    (named : Spec.CNameReads engine.env handle nm) (found : image.find? nm = some ci) :
    (W.decl handle).isSome := by
  obtain ⟨raw, located, _⟩ := (reading.lookup_iff lookup named).mp found
  obtain ⟨declaration, declared, _⟩ := world_declared_of_lookup world located
  simp only [declared, Option.isSome_some]

/-- Authorization checks the result type as a member of the operation's whole defining package. -/
theorem authorized_result_type_present {V : Type v} {W : World} {R : Reading V}
    (pins : ∀ version, SuccessfulLoaderCertificate version)
    (ha : Reader.NamesCoherent R.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    (rendered : Reader.NamesRendered R.env)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image)
    (gate : ∀ n, W.authorized n → native.authorized R.t R.env n = ok true)
    {n op} (authorized : W.authorized n) (operation : W.natOp n = some op) :
    ∃ ci, R.image.find? (nativeOperationResultName op) = some ci := by
  obtain ⟨version, reference, loaded, matched⟩ := authorized_version (gate n authorized)
  let pin := (pins version).reading loaded
  have coherent := reference_load_names_coherent version.source_readable loaded
  have injective : ∀ a b nm, Spec.CNameReads reference.input.env a nm →
      Spec.CNameReads reference.input.env b nm → a = b := by
    intro a b nm hA hB
    obtain ⟨A, hA, heA⟩ := hA
    obtain ⟨B, hB, heB⟩ := hB
    exact coherent.namesInjective a b A B hA hB (heA.symm.trans heB)
  obtain ⟨ids, checked, package, member⟩ :=
    matches_operation_package matched ha coherent hd rendered operation hr hw pin.reads pin.groups
  have dependency : ∀ ci, pin.image.find? (operationName op) = some ci →
      ConstantOccurs (nativeOperationResultName op) ci.toConstantVal.type := by
    intro ci found
    have signature := ((pins version).operationTypes op ci found).2
    rw [signature]
    exact .piBody (.piBody (.const []))
  have resultMember := checked.named_type_dependency hw.nodeStorage hw.levelStorage pin.reads injective member dependency
  obtain ⟨actual, expected, located, _, _⟩ := package.declarations _ resultMember
  exact ⟨actual, located⟩

/-- An authorized comparison checks both Boolean constructors' exact signatures
and safety flags. These are facts about the actual installed declarations. -/
theorem authorized_bool_signatures {V : Type v} {W : World} {R : Reading V}
    (hR : ReadingMatches W R) (pins : ∀ version, SuccessfulLoaderCertificate version)
    (ha : Reader.NamesCoherent R.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    (rendered : Reader.NamesRendered R.env)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image)
    (gate : ∀ n, W.authorized n → native.authorized R.t R.env n = ok true)
    {n op} (authorized : W.authorized n) (operation : W.natOp n = some op)
    (comparison : op = .Beq ∨ op = .Ble) {k}
    (known : W.Known W.known.bool_true k ∨ W.Known W.known.bool_false k) :
    ∃ nm cv raw, Spec.CNameReads R.env k nm ∧
      R.image.find? nm = some (.ctorInfo cv 0 0) ∧ cv.levelParams = [] ∧
      cv.type = .const boolName [] ∧ Spec.lookupDecl R.env k = ok (some raw) ∧
      raw.unsafe_ = false ∧ raw.partial = false := by
  obtain ⟨nm, nmMember, named⟩ : ∃ nm, nm ∈ [boolTrueName, boolFalseName] ∧
      Spec.CNameReads R.env k nm := by
    rcases known with h | h
    · exact ⟨boolTrueName, by simp, hR.known (W.known.bool_true, boolTrueName) (by simp [knownNames]) k h.1⟩
    · exact ⟨boolFalseName, by simp, hR.known (W.known.bool_false, boolFalseName) (by simp [knownNames]) k h.1⟩
  obtain ⟨version, reference, loaded, matched⟩ := authorized_version (gate n authorized)
  let pin := (pins version).reading loaded
  have coherent := reference_load_names_coherent version.source_readable loaded
  have injective : ∀ a b nm, Spec.CNameReads reference.input.env a nm →
      Spec.CNameReads reference.input.env b nm → a = b := by
    intro a b nm hA hB
    obtain ⟨A, hA, heA⟩ := hA
    obtain ⟨B, hB, heB⟩ := hB
    exact coherent.namesInjective a b A B hA hB (heA.symm.trans heB)
  obtain ⟨ids, checked, package, member⟩ :=
    matches_operation_package matched ha coherent hd rendered operation hr hw pin.reads pin.groups
  have boolMembers := (checked.native_constructors hw.nodeStorage hw.levelStorage pin.reads injective
    ((pins version).packageLayout reference loaded) member).2.2 comparison
  obtain ⟨actual, expected, actualFound, expectedFound, equal⟩ := package.declarations nm (boolMembers nm nmMember)
  obtain ⟨cv, ctor⟩ := (pins version).boolConstructors nm nmMember
  cases Option.some.inj (expectedFound.symm.trans ctor)
  obtain ⟨parameters, signature⟩ := (pins version).boolConstructorTypes nm nmMember cv ctor
  have eq := equal.parameter_free parameters
  have same : actual = .ctorInfo cv 0 0 := by
    cases actual <;> simp_all [ReadingEq, eraseHint]
  obtain ⟨raw, rawFound, safe, total⟩ := checked.safe_named hr hw ha pin.reads.nameStorage (boolMembers nm nmMember) named
  exact ⟨nm, cv, raw, named, same ▸ actualFound, parameters, signature, rawFound, safe, total⟩

end Kernel.Proof.Native
