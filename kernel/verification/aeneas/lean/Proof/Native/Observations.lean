import Proof.Native.BooleanResults

open Aeneas Aeneas.Std Result ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.Native
open Nbe

universe v
variable {V : Type v} [SetTheory V]

/-- The result type of a fieldless constructor of a parameter-free singleton
block in `Type` is its family's constant at the empty universe spine. The
declaration key supplies both the former's index count and the constructor's
stored result. -/
theorem InstalledInductiveModel.singleton_fieldless_type
    {image : Env} {cval : Name → (Name → Nat) → V}
    (installed : InstalledInductiveModel image cval)
    {n a : Name} {cv cvA : ConstantVal} {caps : IndCaps}
    (hind : image.find? n = some (.indInfo cv caps)) (hall : caps.all = [n])
    (hp : caps.nparams = 0) (ht : cv.type = .sort (.succ .zero))
    (ha : a ∈ caps.ctors) (hca : image.find? a = some (.ctorInfo cvA 0 0))
    (hu : cvA.levelParams = []) : cvA.type = .const n [] := by
  obtain ⟨data, _, _, hnames, key, _⟩ := installed.coverage n cv caps hind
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
  have indices : data.nIdxAt 0 = 0 := by
    rw [ht, parameters, Nat.zero_add] at former
    cases hi : data.nIdxAt 0 with
    | zero => rfl
    | succ i => simp [hi, Expr.stripPis] at former
  obtain ⟨ctor, hctor, hctorName⟩ := List.mem_map.mp (constructors ▸ ha)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hctor
  have facts := key.constructors 0 component j ctor hj
  have lookup := installed.enrichment.symm.constructor facts.1
  rw [hctorName, hca] at lookup
  obtain ⟨cvEq, _, fields⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj lookup)
  obtain ⟨ds, is, residual, length⟩ := facts.2.2.resid
  rw [← cvEq, parameters, ← fields, hu] at residual
  rw [indices] at length
  have empty : is = [] := List.eq_nil_of_length_eq_zero length
  simpa [Expr.stripPis, empty, hname, structPsAt, Expr.mkAppN] using (congrArg Prod.snd (Option.some.inj residual))

/-- A world's stored constructor belongs to the complete declaration reading
of its actual parent, including its declared parameter and field counts. -/
theorem constructor_parent_image {W : World} {names en image k d parent np nf}
    (world : WorldMatches W names en)
    (reading : Spec.EnvironmentReads en.t en.env image)
    (lookup : Spec.LookupCoherent en.t en.env image)
    (declared : W.decl k = some d) (kind : d.kind = .Constructor parent np nf) :
    ∃ nm cv pn pv caps, Spec.CNameReads en.env k nm ∧
      Spec.CNameReads en.env parent pn ∧
      image.find? nm = some (.ctorInfo cv np.val nf.val) ∧
      image.find? pn = some (.indInfo pv caps) ∧ nm ∈ caps.ctors := by
  rcases world.decls k with ⟨raw, info, found, foundInfo, rawInfo⟩ | ⟨_, absent⟩
  · cases Option.some.inj (declared.symm.trans foundInfo)
    have rawKind : raw.kind = .Constructor parent np nf := rawInfo.kind.symm.trans kind
    obtain ⟨_, installer⟩ := world.installer
    obtain ⟨p, ni, ctors, recursive, all, parentLookup, parentKind, mem⟩ :=
      installer.constructors k raw parent np nf found rawKind
    obtain ⟨ci, rawRead⟩ := world.installedDecl found
    obtain ⟨pi, parentRead⟩ := world.installedDecl parentLookup
    cases rawRead with
    | decl value kindRead =>
      rw [rawKind] at kindRead
      cases kindRead with
      | constructorK =>
        cases parentRead with
        | decl parentValue parentKindRead =>
          rw [parentKind] at parentKindRead
          cases parentKindRead with
          | inductiveK allRead ctorsRead =>
            have hname := lookup.keys k raw found ▸ value.nm
            have parentName := lookup.keys parent p parentLookup ▸ parentValue.nm
            obtain ⟨cn, _, memberName⟩ := Spec.forall₂_mem_left ctorsRead mem
            have eq := hname.functional memberName
            refine ⟨_, _, _, _, _, hname, parentName,
              (reading.lookup_iff lookup hname).mpr ⟨raw, found, .decl value (by rw [rawKind]; exact .constructorK)⟩,
              (reading.lookup_iff lookup parentName).mpr
                ⟨p, parentLookup, .decl parentValue (by rw [parentKind]; exact .inductiveK allRead ctorsRead)⟩, ?_⟩
            exact eq ▸ ‹cn ∈ _›
  · simp [declared] at absent

/-- A constructor sharing the parent of a pinned Boolean constructor is
one of the two fieldless constructors of that complete block. The parent's
identity follows from its stored result type and general block coverage. -/
theorem bool_sibling_image {W : World} {names en image}
    (world : WorldMatches W names en)
    (reading : Spec.EnvironmentReads en.t en.env image)
    (lookup : Spec.LookupCoherent en.t en.env image)
    (installed : InstalledInductiveModel image (cval : Name → (Name → Nat) → V))
    (hind : image.find? boolName =
      some (nativeResultInductive boolName [boolFalseName, boolTrueName]))
    (hctors : ∀ nm ∈ [boolTrueName, boolFalseName], ∃ cv,
      image.find? nm = some (.ctorInfo cv 0 0) ∧ cv.levelParams = [])
    {kb k' db d' parent np nf np' nf' nm}
    (knownName : Spec.CNameReads en.env kb nm) (known : nm ∈ [boolTrueName, boolFalseName])
    (knownDecl : W.decl kb = some db) (knownKind : db.kind = .Constructor parent np nf)
    (otherDecl : W.decl k' = some d') (otherKind : d'.kind = .Constructor parent np' nf') :
    ∃ name_ cv, Spec.CNameReads en.env k' name_ ∧
      name_ ∈ [boolTrueName, boolFalseName] ∧
      image.find? name_ = some (.ctorInfo cv 0 0) ∧ cv.levelParams = [] ∧
      np'.val = 0 ∧ nf'.val = 0 := by
  obtain ⟨nameA, cvA, parentA, pvA, capsA, hnameA, hpA, hcA, hiA, hmA⟩ :=
    constructor_parent_image world reading lookup knownDecl knownKind
  have hnameEq := hnameA.functional knownName
  subst nameA
  obtain ⟨cv, hc, hu⟩ := hctors nm known
  rw [hc] at hcA
  obtain ⟨rfl, hnp, hnf⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hcA)
  have ht := installed.singleton_fieldless_type hind rfl rfl rfl
    (by simpa [nativeResultInductive, or_comm] using known)
    hc hu
  have parentBool : parentA = boolName := installed.fieldless_owner hiA hmA
    (by simpa only [← hnp, ← hnf] using hc) hu ht
  obtain ⟨nameB, cvB, parentB, pvB, capsB, hnameB, hpB, hcB, hiB, hmB⟩ :=
    constructor_parent_image world reading lookup otherDecl otherKind
  obtain rfl := hpB.functional hpA
  rw [parentBool, hind] at hiB
  cases Option.some.inj hiB
  have member : nameB ∈ [boolTrueName, boolFalseName] := by
    simpa [nativeResultInductive, or_comm] using hmB
  obtain ⟨cv', hc', hu'⟩ := hctors nameB member
  rw [hc'] at hcB
  obtain ⟨_, hnp', hnf'⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hcB)
  exact ⟨nameB, cv', hnameB, member, hc', hu', hnp'.symm, hnf'.symm⟩

omit [SetTheory V] in
/-- A parameter-free constant's denotation uses the unchanged assignment,
regardless of how its empty universe spine is represented in the code. -/
theorem constDen_parameter_free {R : Reading V} {k nm ci us φ Z}
    (name_ : Spec.CNameReads R.env k nm) (lookup : R.image.find? nm = some ci)
    (params : ci.toConstantVal.levelParams = []) (denotes : R.ConstDen k us φ Z) :
    Z = R.cval nm φ := by
  obtain ⟨nm', ci', name', lookup', _, value⟩ := denotes
  obtain rfl := name'.functional name_
  cases Option.some.inj (lookup.symm.trans lookup')
  have emptyAssignment : substOf [] us φ = φ := by cases us <;> rfl
  simpa only [params, emptyAssignment] using value

/-- Authorization and installed-block coverage establish the Boolean
observation for exposures at their declared constructor arities. The typed
run supplies arity and grading; the proof uses the actual parent metadata,
complete pinned block syntax and its general constructor injection law. -/
theorem boolObservation_of_authorization {W : World} {R : Reading V} {names en}
    (world : WorldMatches W names en)
    (terms : R.t = en.t) (environment : R.env = en.env)
    (installed : InstalledInductiveModel R.image R.cval)
    (hR : ReadingMatches W R) (pins : ∀ version, SuccessfulLoaderCertificate version)
    (ha : Reader.NamesCoherent R.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    (rendered : Reader.NamesRendered R.env)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image)
    (gate : ∀ n, W.authorized n → native.authorized R.t R.env n = ok true) :
    BoolObservation W R := by
  refine ⟨authorized_bool_denotes hR pins ha hd rendered hr hw gate, ?_⟩
  intro n op auth operation comparison Δ θ k k' us' es' Z hk hsib harity hZ _ hden
  obtain ⟨hind, ctors⟩ := authorized_bool_syntax pins ha hd rendered hr hw gate auth operation comparison
  have knownName : ∀ kb, KnownBool W kb →
      ∃ nm, nm ∈ [boolTrueName, boolFalseName] ∧ Spec.CNameReads R.env kb nm := by
    intro kb known
    rcases known with ⟨ht, _⟩ | ⟨hf, _⟩
    · exact ⟨boolTrueName, by simp, hR.known (W.known.bool_true, boolTrueName) (by simp [knownNames]) kb ht⟩
    · exact ⟨boolFalseName, by simp, hR.known (W.known.bool_false, boolFalseName) (by simp [knownNames]) kb hf⟩
  obtain ⟨kb, cd, parent, np, nf, dk, np', nf', hkb, hcd, hck, hdk, hkk⟩ := hsib
  obtain ⟨nm, member, hname⟩ := knownName kb hkb
  obtain ⟨nmB, cvB, hnameB, memberB, lookupB, paramsB, npB, nfB⟩ :=
    bool_sibling_image world
      (by simpa only [terms, environment] using hr)
      (by simpa only [terms, environment] using hw)
      installed hind ctors (by simpa only [environment] using hname) member hdk hkk hcd hck
  have hnameB : Spec.CNameReads R.env k' nmB := by simpa only [environment] using hnameB
  have empty : es' = [] := by
    obtain ⟨d, parent', np'', nf'', args, decl, kind, spine, length⟩ := harity
    cases Option.some.inj (hcd.symm.trans decl)
    obtain ⟨_, ep, ef⟩ := env.Kind.Constructor.inj (hck.symm.trans kind)
    have len : args.length = 0 := by simpa only [← ep, ← ef, npB, nfB] using length
    rw [List.eq_nil_of_length_eq_zero len] at spine
    exact spine
  rw [empty] at hden
  have valueB := constDen_parameter_free hnameB lookupB paramsB hden.const_inv
  obtain ⟨nmA, memberA, hnameA⟩ := knownName k hk
  obtain ⟨cvA, lookupA, paramsA⟩ := ctors nmA memberA
  have valueA := constDen_parameter_free hnameA lookupA paramsA hZ
  have sameName := installed.fieldless_names_injective hind rfl rfl rfl
    (by simpa [nativeResultInductive, or_comm] using memberB)
    (by simpa [nativeResultInductive, or_comm] using memberA)
    lookupB lookupA θ.φ (valueB.symm.trans valueA)
  exact ⟨hw.names k' k nmA (sameName ▸ hnameB) hnameA, empty⟩

/-- A stored Nat zero leaf has the direct basis interpretation of zero.
The model's basis law is conditional on the actual declaration lookup. -/
theorem InstalledInductiveModel.natZero_value
    {image : Env} {cval : Name → (Name → Nat) → V}
    (installed : InstalledInductiveModel image cval) {ci : ConstantInfo}
    (lookup : image.find? natZeroName = some ci) (φ : Name → Nat) :
    cval natZeroName φ = natzero := by
  obtain ⟨checked, lookup', _⟩ := installed.enrichment.symm.signature lookup
  rw [installed.agrees,
    installed.model.acval_pinned lookup' (by decide +kernel) (by rfl)]
  rfl

/-- A stored Nat successor leaf has the direct basis interpretation of
successor, whose function-space domain is exactly the natural numbers. -/
theorem InstalledInductiveModel.natSucc_value
    {image : Env} {cval : Name → (Name → Nat) → V}
    (installed : InstalledInductiveModel image cval) {ci : ConstantInfo}
    (lookup : image.find? natSuccName = some ci) (φ : Name → Nat) :
    cval natSuccName φ = natSuccV V := by
  obtain ⟨checked, lookup', _⟩ := installed.enrichment.symm.signature lookup
  rw [installed.agrees,
    installed.model.acval_pinned lookup' (by decide +kernel) (by rfl)]
  rfl

/-- Numeral denotation in the installed interpretation is exactly the finite
ordinal. Existence and injectivity follow from the two stored basis leaves,
without an arithmetic or native-operation equation as a premise. -/
theorem natDen_iff_vnat {R : Reading V}
    (installed : InstalledInductiveModel R.image R.cval) {zero succ : ConstantInfo}
    (hz : R.image.find? natZeroName = some zero)
    (hs : R.image.find? natSuccName = some succ) (φ : Name → Nat) :
    ∀ k X, R.NatDen φ k X ↔ X = vnat k := by
  obtain ⟨cz, hcz, ez⟩ := installed.enrichment.symm.signature hz
  obtain ⟨cs, hcs, es⟩ := installed.enrichment.symm.signature hs
  have zp := ez.symm.trans (congrArg ConstantInfo.toConstantVal
    (installed.model.basis_pinned natZeroName cz hcz (by decide +kernel)).1)
  have sp := es.symm.trans (congrArg ConstantInfo.toConstantVal
    (installed.model.basis_pinned natSuccName cs hcs (by decide +kernel)).1)
  have zeroParams : zero.toConstantVal.levelParams = [] := by rw [zp]; rfl
  have succParams : succ.toConstantVal.levelParams = [] := by rw [sp]; rfl
  have zeroDen : ∀ ρ, Denotes R.cval R.image φ ρ (.const natZeroName []) (natzero : V) := by
    intro ρ
    have h := Denotes.const (cval := R.cval) (φ := φ) (ρ := ρ) hz
      (by rw [zeroParams]; rfl : [].length = zero.toConstantVal.levelParams.length)
    simpa only [zeroParams, Level.substFn, installed.natZero_value hz] using h
  have succDen : ∀ ρ, Denotes R.cval R.image φ ρ (.const natSuccName []) (natSuccV V) := by
    intro ρ
    have h := Denotes.const (cval := R.cval) (φ := φ) (ρ := ρ) hs
      (by rw [succParams]; rfl : [].length = succ.toConstantVal.levelParams.length)
    simpa only [succParams, Level.substFn, installed.natSucc_value hs] using h
  have denotes : ∀ k, R.NatDen φ k (vnat k) := by
    intro k
    induction k with
    | zero => simpa only [Reading.NatDen, natLitToConstructor, natzero, vnat] using zeroDen (fun _ => pt)
    | succ k ih =>
      have appDen := Denotes.app (succDen (fun _ => pt)) (Denotes.natLit ih)
      simpa only [Reading.NatDen, natLitToConstructor, natSuccV_app V (vnat_mem_omega k), natsucc, vnat] using appDen
  intro k X
  exact ⟨fun h => Denotes_functional h (denotes k), fun h => h ▸ denotes k⟩

end Kernel.Proof.Native
