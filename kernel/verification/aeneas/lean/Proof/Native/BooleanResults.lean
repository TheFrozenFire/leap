import Proof.Native.AuthorizedSemantics
import Proof.Nbe.StructuralNames
import Proof.Nbe.CheckedDeclarations

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.Native
open Nbe ModelConstruction

/-- Authorization of a comparison checks the whole pinned Bool block and its
two fieldless constructors. This is a declaration-syntax consequence of the
matcher, independent of the model's interpretation. -/
theorem authorized_bool_syntax {V : Type v} {W : World} {R : Reading V}
    (pins : ∀ version, SuccessfulLoaderCertificate version)
    (ha : Reader.NamesCoherent R.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    (rendered : Reader.NamesRendered R.env)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image)
    (gate : ∀ n, W.authorized n → native.authorized R.t R.env n = ok true)
    {n op} (authorized : W.authorized n) (operation : W.natOp n = some op)
    (comparison : op = .Beq ∨ op = .Ble) :
    R.image.find? boolName =
        some (nativeResultInductive boolName [boolFalseName, boolTrueName]) ∧
      ∀ nm ∈ [boolTrueName, boolFalseName], ∃ cv,
        R.image.find? nm = some (.ctorInfo cv 0 0) ∧ cv.levelParams = [] ∧ cv.type = .const boolName [] := by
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
  have layout := (pins version).packageLayout reference loaded
  have boolMember := checked.named_type_dependency hw.nodeStorage hw.levelStorage pin.reads injective member
    (fun ci => layout.boolDependency op ci comparison)
  constructor
  · obtain ⟨a, b, actual, expected, equal⟩ := package.declarations boolName boolMember
    cases Option.some.inj (expected.symm.trans (pins version).boolInductive)
    have eq := equal.parameter_free rfl
    have same : a = nativeResultInductive boolName [boolFalseName, boolTrueName] := by
      cases a <;> simp_all [ReadingEq, eraseHint, nativeResultInductive]
    exact same ▸ actual
  · have boolMembers := (checked.native_constructors hw.nodeStorage hw.levelStorage pin.reads injective layout member).2.2 comparison
    intro nm hnm
    obtain ⟨a, b, actual, expected, equal⟩ := package.declarations nm (boolMembers nm hnm)
    obtain ⟨cv, ctor⟩ := (pins version).boolConstructors nm hnm
    cases Option.some.inj (expected.symm.trans ctor)
    obtain ⟨ci, lookup, params⟩ := (pins version).referenceLayout.bools nm hnm
    cases Option.some.inj (lookup.symm.trans ctor)
    have eq := equal.parameter_free params
    have same : a = .ctorInfo cv 0 0 := by
      cases a <;> simp_all [ReadingEq, eraseHint]
    exact ⟨cv, same ▸ actual, params, ((pins version).boolConstructorTypes nm hnm cv ctor).2⟩

/-- Under an authorized comparison the two pinned Boolean values are
distinct. The general installed-block coverage law supplies their constructor
injection law; no Boolean-specific model bridge is assumed. -/
theorem authorized_bool_values_distinct {V : Type v} [SetTheory V] {clean : Name → Prop}
    {W : World} {R : Reading V}
    (installed : InstalledInductiveModel R.image clean R.cval)
    (cleanBool : clean boolName)
    (pins : ∀ version, SuccessfulLoaderCertificate version)
    (ha : Reader.NamesCoherent R.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    (rendered : Reader.NamesRendered R.env)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image)
    (gate : ∀ n, W.authorized n → native.authorized R.t R.env n = ok true)
    {n op} (authorized : W.authorized n) (operation : W.natOp n = some op)
    (comparison : op = .Beq ∨ op = .Ble) (φ : Name → Nat) :
    R.cval boolTrueName φ ≠ R.cval boolFalseName φ := by
  obtain ⟨hind, ctors⟩ := authorized_bool_syntax pins ha hd rendered hr hw gate authorized operation comparison
  obtain ⟨cvA, hca, _⟩ := ctors boolTrueName (by simp)
  obtain ⟨cvB, hcb, _⟩ := ctors boolFalseName (by simp)
  intro equal
  have names := installed.fieldless_names_injective hind cleanBool rfl rfl rfl
    (by simp) (by simp) hca hcb φ equal
  exact (by decide : boolTrueName ≠ boolFalseName) names

/-- A complete constructor reading determines the world's current class.
The declaration lookup, rather than a cached neutral's class, supplies it. -/
theorem constructor_class_of_image {W : World} {names en image k nm cv np nf}
    (world : WorldMatches W names en)
    (reading : Spec.EnvironmentReads en.t en.env image)
    (lookup : Spec.LookupCoherent en.t en.env image)
    (present : (W.decl k).isSome) (hname : Spec.CNameReads en.env k nm)
    (found : image.find? nm = some (.ctorInfo cv np nf)) : W.cls k = .Constructor := by
  obtain ⟨raw, hr, read⟩ := (reading.lookup_iff lookup hname).mp found
  rcases world.decls k with ⟨raw', info, hr', hi, hinfo⟩ | ⟨_, absent⟩
  · cases Option.some.inj (Result.ok_injective (hr'.symm.trans hr))
    cases read with
    | decl signature kind =>
      generalize hk : raw.kind = rawKind at kind
      cases kind with
      | constructorK => simp [World.cls, classOf, hi, hinfo.kind, hk]
  · simp [absent] at present

/-- Authorization of a native comparison checks both Boolean declarations
in its whole pinned package. Their actual readings are parameter-free,
fieldless constructors, including in inputs with unrelated unclean axioms. -/
theorem authorized_bool_declarations {V : Type v} {W : World} {R : Reading V}
    (hR : ReadingMatches W R) (pins : ∀ version, SuccessfulLoaderCertificate version)
    (ha : Reader.NamesCoherent R.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    (rendered : Reader.NamesRendered R.env)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image)
    (gate : ∀ n, W.authorized n → native.authorized R.t R.env n = ok true) :
    ∀ n op k, W.authorized n → W.natOp n = some op → (op = .Beq ∨ op = .Ble) →
      W.Known W.known.bool_true k ∨ W.Known W.known.bool_false k →
      ∃ nm cv, Spec.CNameReads R.env k nm ∧
        R.image.find? nm = some (.ctorInfo cv 0 0) ∧ cv.levelParams = [] := by
  intro n op k authorized operation comparison known
  have hsyntax := (authorized_bool_syntax pins ha hd rendered hr hw gate authorized operation comparison).2
  have nameReading : ∃ nm, nm ∈ [boolTrueName, boolFalseName] ∧ Spec.CNameReads R.env k nm := by
    rcases known with ⟨trueName, _⟩ | ⟨falseName, _⟩
    · exact ⟨boolTrueName, by simp,
        hR.known (W.known.bool_true, boolTrueName) (by simp [knownNames]) k trueName⟩
    · exact ⟨boolFalseName, by simp,
        hR.known (W.known.bool_false, boolFalseName) (by simp [knownNames]) k falseName⟩
  obtain ⟨nm, member, hname⟩ := nameReading
  obtain ⟨cv, lookup, params, _⟩ := hsyntax nm member
  exact ⟨nm, cv, hname, lookup, params⟩

/-- Authorization of a native comparison pins both Boolean result declarations
as constructors in the actual world. -/
theorem authorized_bool_constructors {V : Type v} {W : World} {R : Reading V}
    {names en} (world : WorldMatches W names en)
    (terms : R.t = en.t) (environment : R.env = en.env)
    (hR : ReadingMatches W R) (pins : ∀ version, SuccessfulLoaderCertificate version)
    (ha : Reader.NamesCoherent R.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    (rendered : Reader.NamesRendered R.env)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image)
    (gate : ∀ n, W.authorized n → native.authorized R.t R.env n = ok true) :
    ∀ n op k, W.authorized n → W.natOp n = some op → (op = .Beq ∨ op = .Ble) →
      W.Known W.known.bool_true k ∨ W.Known W.known.bool_false k →
      W.cls k = .Constructor := by
  intro n op k authorized operation comparison known
  obtain ⟨nm, cv, hname, lookup, _⟩ :=
    authorized_bool_declarations hR pins ha hd rendered hr hw gate n op k authorized operation comparison known
  exact constructor_class_of_image world
    (by simpa only [terms, environment] using hr)
    (by simpa only [terms, environment] using hw) (by rcases known with h | h <;> exact h.2)
    (by simpa only [environment] using hname) lookup

/-- The known results of an authorized comparison denote at every assignment.
Existence follows from the matched parameter-free Boolean declarations;
separation of the two resulting values is a model property. -/
theorem authorized_bool_denotes {V : Type v} {W : World} {R : Reading V}
    (hR : ReadingMatches W R) (pins : ∀ version, SuccessfulLoaderCertificate version)
    (ha : Reader.NamesCoherent R.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    (rendered : Reader.NamesRendered R.env)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image)
    (gate : ∀ n, W.authorized n → native.authorized R.t R.env n = ok true) :
    ∀ n op, W.authorized n → W.natOp n = some op → (op = .Beq ∨ op = .Ble) →
      ∀ k φ, KnownBool W k → ∃ X, R.ConstDen k [] φ X := by
  intro n op authorized operation comparison k φ known
  obtain ⟨nm, cv, hname, lookup, params⟩ :=
    authorized_bool_declarations hR pins ha hd rendered hr hw gate n op k authorized operation comparison known
  exact ⟨_, nm, .ctorInfo cv 0 0, hname, lookup, by change [].length = cv.levelParams.length; rw [params]; rfl, rfl⟩

/-- Known character conversion and successor handles have distinct structural
names. This holds independently of their declaration kinds and of native
authorization, including in accepted environments containing unclean axioms. -/
theorem charNotSucc_of_readingMatches {V : Type v} {W : World} {R : Reading V}
    (hR : ReadingMatches W R) :
    ∀ k, W.Known W.known.char_of_nat k → W.known.nat_succ ≠ some k := by
  intro k hk hs
  have hc := hR.known (W.known.char_of_nat, charOfNatName) (by simp [knownNames]) k hk.1
  have hn := hR.known (W.known.nat_succ, natSuccName) (by simp [knownNames]) k hs
  exact (by decide : charOfNatName ≠ natSuccName) (hc.functional hn)

end Kernel.Proof.Native
