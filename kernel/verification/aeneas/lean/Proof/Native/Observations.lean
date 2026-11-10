import Proof.Native.BooleanResults

open Aeneas Aeneas.Std Result ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.Native
open Nbe ModelConstruction

universe v
variable {V : Type v} [SetTheory V]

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
    obtain ⟨p, ni, ctors, recursive, reflexive, nested, all, parentLookup, parentKind, mem⟩ :=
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
theorem bool_sibling_image {clean : Name → Prop} {W : World} {names en image}
    (world : WorldMatches W names en)
    (reading : Spec.EnvironmentReads en.t en.env image)
    (lookup : Spec.LookupCoherent en.t en.env image)
    (installed : InstalledInductiveModel image clean (cval : Name → (Name → Nat) → V))
    (cleanParents : ConstructorOwnersClean image clean [boolTrueName, boolFalseName])
    (hind : image.find? boolName =
      some (nativeResultInductive boolName [boolFalseName, boolTrueName]))
    (hctors : ∀ nm ∈ [boolTrueName, boolFalseName], ∃ cv,
      image.find? nm = some (.ctorInfo cv 0 0) ∧ cv.levelParams = [] ∧ cv.type = .const boolName [])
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
  obtain ⟨cv, hc, hu, ht⟩ := hctors nm known
  rw [hc] at hcA
  obtain ⟨rfl, hnp, hnf⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hcA)
  have parentBool : parentA = boolName := installed.fieldless_owner hiA (cleanParents _ _ _ hiA ⟨nm, known, hmA⟩) hmA
    (by simpa only [← hnp, ← hnf] using hc) hu ht ⟨_, _, hind⟩
  obtain ⟨nameB, cvB, parentB, pvB, capsB, hnameB, hpB, hcB, hiB, hmB⟩ :=
    constructor_parent_image world reading lookup otherDecl otherKind
  obtain rfl := hpB.functional hpA
  rw [parentBool, hind] at hiB
  cases Option.some.inj hiB
  have member : nameB ∈ [boolTrueName, boolFalseName] := by
    simpa [nativeResultInductive, or_comm] using hmB
  obtain ⟨cv', hc', hu', _⟩ := hctors nameB member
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
theorem boolObservation_of_authorization {clean : Name → Prop} {W : World} {R : Reading V} {names en}
    (world : WorldMatches W names en)
    (terms : R.t = en.t) (environment : R.env = en.env)
    (installed : InstalledInductiveModel R.image clean R.cval)
    (cleanParents : ConstructorOwnersClean R.image clean [boolTrueName, boolFalseName])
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
      installed cleanParents hind ctors (by simpa only [environment] using hname) member hdk hkk hcd hck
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
  obtain ⟨cvA, lookupA, paramsA, _⟩ := ctors nmA memberA
  have valueA := constDen_parameter_free hnameA lookupA paramsA hZ
  have sameName := installed.fieldless_names_injective hind (cleanParents _ _ _ hind ⟨boolTrueName, by simp, by simp [nativeResultInductive]⟩) rfl rfl rfl
    (by simpa [nativeResultInductive, or_comm] using memberB)
    (by simpa [nativeResultInductive, or_comm] using memberA)
    lookupB lookupA θ.φ (valueB.symm.trans valueA)
  exact ⟨hw.names k' k nmA (sameName ▸ hnameB) hnameA, empty⟩

end Kernel.Proof.Native
