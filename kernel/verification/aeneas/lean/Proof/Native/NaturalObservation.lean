import Proof.Native.NaturalBasis

open Aeneas Aeneas.Std Result ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.Native
open Nbe ModelConstruction

universe v
variable {V : Type v} [SetTheory V]

omit [SetTheory V] in
/-- Declared constructor arity in the world is the same arity in its
complete environment reading. This transports the typed run's argument count
to the declaration on which the model's block law is keyed. -/
theorem declaredCtorArity_image {W : World} {R : Reading V} {names en k nm cv np nf es}
    (world : WorldMatches W names en)
    (terms : R.t = en.t) (environment : R.env = en.env)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image)
    (name_ : Spec.CNameReads R.env k nm)
    (lookup : R.image.find? nm = some (.ctorInfo cv np nf))
    (arity : DeclaredCtorArity W k es) :
    ∃ args, es = appElims args ∧ args.length = np + nf := by
  obtain ⟨d, parent, params, fields, args, declared, kind, spine, length⟩ := arity
  obtain ⟨nm', cv', _, _, _, hn, _, hc, _, _⟩ := constructor_parent_image world
    (by simpa only [terms, environment] using hr)
    (by simpa only [terms, environment] using hw) declared kind
  have hn : Spec.CNameReads R.env k nm' := by simpa only [environment] using hn
  have equal := hn.functional name_
  rw [equal, lookup] at hc
  obtain ⟨_, ep, ef⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hc)
  exact ⟨args, spine, by simpa only [← ep, ← ef] using length⟩

/-- A constructor of a known Nat constructor's actual parent has one of
Nat's two structural names. The matched reference fixes the stored signature;
the installer supplies the common parent and its complete constructor list. -/
theorem nat_sibling_image {clean : Name → Prop} {W : World} {R : Reading V} {names en}
    (world : WorldMatches W names en)
    (terms : R.t = en.t) (environment : R.env = en.env)
    (installed : InstalledInductiveModel R.image clean R.cval)
    (cleanParents : ConstructorOwnersClean R.image clean [natZeroName, natSuccName])
    (basis : NativeNatBasis R.image R.cval)
    (hR : ReadingMatches W R)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image)
    {k} (sibling : IsNatCtor W k) :
    ∃ nm cv np nf, Spec.CNameReads R.env k nm ∧
      nm ∈ [natZeroName, natSuccName] ∧
      R.image.find? nm = some (.ctorInfo cv np nf) := by
  obtain ⟨kn, cd, parent, np, nf, dk, np', nf', known, declared, kind, knownDecl, knownKind⟩ := sibling
  have reading : Spec.EnvironmentReads en.t en.env R.image := by simpa only [terms, environment] using hr
  have lookup : Spec.LookupCoherent en.t en.env R.image := by simpa only [terms, environment] using hw
  obtain ⟨nmA, cvA, parentA, pvA, capsA, hnA, hpA, hcA, hiA, hmA⟩ :=
    constructor_parent_image world reading lookup knownDecl knownKind
  have hnA : Spec.CNameReads R.env kn nmA := by simpa only [environment] using hnA
  have hsyntax : cvA.levelParams = [] ∧
      ∃ domains, cvA.type.stripPis (np'.val + nf'.val) = some (domains, .const natName []) := by
    rcases known with hz | hs
    · have name_ := hnA.functional
        (hR.known (W.known.nat_zero, natZeroName) (by simp [knownNames]) kn hz.1)
      rw [name_] at hcA
      have pin := Option.some.inj (hcA.symm.trans basis.zero)
      change ConstantInfo.ctorInfo cvA np'.val nf'.val = natZeroA at pin
      obtain ⟨cvEq, ep, ef⟩ := ConstantInfo.ctorInfo.inj pin
      rw [cvEq, ep, ef]
      exact ⟨rfl, [], rfl⟩
    · have name_ := hnA.functional
        (hR.known (W.known.nat_succ, natSuccName) (by simp [knownNames]) kn hs.1)
      rw [name_] at hcA
      have pin := Option.some.inj (hcA.symm.trans basis.succ)
      change ConstantInfo.ctorInfo cvA np'.val nf'.val = natSuccA at pin
      obtain ⟨cvEq, ep, ef⟩ := ConstantInfo.ctorInfo.inj pin
      rw [cvEq, ep, ef]
      exact ⟨rfl, [.const natName []], rfl⟩
  obtain ⟨domains, strip⟩ := hsyntax.2
  have knownName : nmA ∈ [natZeroName, natSuccName] := by
    rcases known with hz | hs
    · rw [hnA.functional (hR.known (W.known.nat_zero, natZeroName) (by simp [knownNames]) kn hz.1)]; simp
    · rw [hnA.functional (hR.known (W.known.nat_succ, natSuccName) (by simp [knownNames]) kn hs.1)]; simp
  have parentNat : parentA = natName := installed.constructor_owner hiA (cleanParents _ _ _ hiA ⟨nmA, knownName, hmA⟩) hmA hcA hsyntax.1 strip ⟨_, _, basis.nat⟩
  obtain ⟨nmB, cvB, parentB, pvB, capsB, hnB, hpB, hcB, hiB, hmB⟩ :=
    constructor_parent_image world reading lookup declared kind
  obtain rfl := hpB.functional hpA
  rw [parentNat] at hiB
  rw [basis.nat] at hiB
  cases Option.some.inj hiB
  have member : nmB ∈ [natZeroName, natSuccName] := by
    simpa only [nativeResultInductive] using hmB
  exact ⟨nmB, cvB, np.val, nf.val,
    by simpa only [environment] using hnB, member, hcB⟩

/-- Grading of a declared successor application forces the argument into
the natural-number domain. A graph has a unique domain, so the existential
function space in `ValGraded.gApp` suffices once the head is the pinned Nat
successor and the spine has its declared single argument. -/
theorem graded_natSucc_argument {W : World} {R : Reading V} {Δ θ k us a cv np nf}
    (basis : NativeNatBasis R.image R.cval)
    (name_ : Spec.CNameReads R.env k natSuccName)
    (lookup : R.image.find? natSuccName = some (.ctorInfo cv np nf))
    (params : cv.levelParams = [])
    (graded : ValGraded W R Δ θ (.neutral (.const k us .Constructor) [.app a])) :
    ∃ X, ValDenotes W R Δ θ a X ∧ X ∈ˢ (omega : V) := by
  generalize hs : (CVal.neutral (.const k us .Constructor) [.app a]) = value at graded
  cases graded with
  | @gApp _ _ _ es a' F X _ _ hF hX slot =>
    simp only [CVal.neutral.injEq] at hs
    obtain ⟨rfl, hes⟩ := hs
    have spine : ([] : List CElim) ++ [.app a] = es ++ [.app a'] := hes
    obtain ⟨rfl, arg⟩ := List.append_inj' spine rfl
    cases arg
    have hF := (constDen_parameter_free name_ lookup params (ValDenotes.const_inv hF)).trans
      (basis.succValue θ.φ)
    rw [hF] at slot
    obtain ⟨u, A, B, hmem, hA, _, _⟩ := slot
    have nonpoint : natSuccV V ≠ (pt : V) := (mem_piR_pos Nat.one_ne_zero (natSuccV_mem V)).2.2.2
    have hu : u ≠ 0 := fun hu => nonpoint (eq_pt_of_mem_piR_zero (hu ▸ hmem))
    have domain : A = (omega : V) := piR_dom_unique hu Nat.one_ne_zero hmem (natSuccV_mem V)
    exact ⟨X, hX, domain ▸ hA⟩
  | gProj =>
    simp only [CVal.neutral.injEq] at hs
    have h := congrArg List.getLast? hs.2
    simp at h
  | _ => simp at hs

/-- A typed Nat constructor exposure at its declared arity is zero or
successor of the supplied field denotation's predecessor. All application and
field-membership evidence uses the typed run's chosen interpretation. -/
theorem nat_ctor_observation {clean : Name → Prop} {W : World} {R : Reading V} {names en}
    (world : WorldMatches W names en)
    (terms : R.t = en.t) (environment : R.env = en.env)
    (installed : InstalledInductiveModel R.image clean R.cval)
    (cleanParents : ConstructorOwnersClean R.image clean [natZeroName, natSuccName])
    (basis : NativeNatBasis R.image R.cval)
    (hR : ReadingMatches W R)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image)
    {Δ θ j k us es Z} (sibling : IsNatCtor W k) (arity : DeclaredCtorArity W k es)
    (typed : CtorExposureDenotes W R Δ θ k us es Z)
    (numeral : R.NatDen θ.φ j Z) :
    (j = 0 ∧ W.Known W.known.nat_zero k ∧ es = []) ∨
    (∃ i a X, j = i + 1 ∧ W.Known W.known.nat_succ k ∧ es = [.app a] ∧ NatRep W R Δ θ a X i) := by
  have numbered := natDen_iff_vnat basis θ.φ j Z |>.mp numeral
  obtain ⟨nm, cv, np, nf, hname, member, lookup⟩ :=
    nat_sibling_image world terms environment installed cleanParents basis hR hr hw sibling
  have knownNames :
      (Spec.CNameReads en.env k natZeroName → W.Known W.known.nat_zero k) ∧
      (Spec.CNameReads en.env k natSuccName → W.Known W.known.nat_succ k) := by
    obtain ⟨d, parent, np, nf, args, decl, kind, _⟩ := arity
    exact world.natConstructors k d parent np nf decl kind
  obtain ⟨tn, tv, tp, tf, targs, values, C, tnRead, tlookup, tspine, tden, hC, htele, value⟩ := typed
  have namesEq := tnRead.functional hname
  rw [namesEq, lookup] at tlookup
  obtain ⟨cvEq, _, _⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj tlookup)
  rw [← cvEq] at htele
  obtain ⟨args, spine, length⟩ := declaredCtorArity_image world terms environment hr hw hname lookup arity
  have sameArgs : args = targs := by
    simpa only [appArgs_appElims, Option.some.injEq] using congrArg appArgs (spine.symm.trans tspine)
  subst targs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have pin := Option.some.inj (lookup.symm.trans basis.zero)
    change ConstantInfo.ctorInfo cv np nf = natZeroA at pin
    obtain ⟨cvEq, ep, ef⟩ := ConstantInfo.ctorInfo.inj pin
    have len : args.length = 0 := by simpa only [ep, ef] using length
    have emptyArgs := List.eq_nil_of_length_eq_zero len
    rw [emptyArgs] at spine tden
    have empty : es = [] := by simpa only [appElims, List.map_nil] using spine
    cases tden
    have params : cv.levelParams = [] := by rw [cvEq]
    have head := (constDen_parameter_free hname lookup params hC).trans
      (basis.zeroValue θ.φ)
    have value' : Z = vnat 0 := by simpa only [appN, List.foldl_nil, head, vnat, natzero] using value
    exact .inl ⟨vnat_inj (numbered.symm.trans value'),
      knownNames.1 (by simpa only [environment] using hname), empty⟩
  · have pin := Option.some.inj (lookup.symm.trans basis.succ)
    change ConstantInfo.ctorInfo cv np nf = natSuccA at pin
    obtain ⟨cvEq, ep, ef⟩ := ConstantInfo.ctorInfo.inj pin
    have len : args.length = 1 := by simpa only [ep, ef] using length
    obtain ⟨a, argsEq⟩ := List.length_eq_one_iff.mp len
    rw [argsEq] at spine tden
    have shape : es = [.app a] := spine
    cases tden with
    | cons hX tail =>
      cases tail
      have params : cv.levelParams = [] := by rw [cvEq]
      have emptyAssignment : substOf [] us θ.φ = θ.φ := by cases us <;> rfl
      rw [cvEq] at htele
      simp only [emptyAssignment, ExprTele] at htele
      obtain ⟨A, hA, inA, _⟩ := htele
      have eqA : A = (omega : V) := by
        cases hA with
        | const found _ => exact basis.natValue _
      have inNat := eqA ▸ inA
      obtain ⟨i, eq⟩ := mem_omega_iff.mp inNat
      have head := (constDen_parameter_free hname lookup params hC).trans
        (basis.succValue θ.φ)
      have result : Z = vnat (i + 1) := by
        rw [value, head]
        simp only [appN, List.foldl_cons, List.foldl_nil, eq,
          natSuccV_app V (vnat_mem_omega i), natsucc, vnat]
      exact .inr ⟨i, a, _, vnat_inj (numbered.symm.trans result),
        knownNames.2 (by simpa only [environment] using hname), shape,
        hX, (natDen_iff_vnat basis θ.φ i _).mpr eq⟩

omit [SetTheory V] in
/-- Every authorized native operation checks both Nat leaves in its complete
reference package. Successful loading supplies the reference witness. -/
theorem authorized_nat_leaves {W : World} {R : Reading V}
    (pins : ∀ version, SuccessfulLoaderCertificate version)
    (ha : Reader.NamesCoherent R.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    (rendered : Reader.NamesRendered R.env)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image)
    (gate : ∀ n, W.authorized n → native.authorized R.t R.env n = ok true)
    {n op} (authorized : W.authorized n) (operation : W.natOp n = some op) :
    ∃ zero succ, R.image.find? natZeroName = some zero ∧
      R.image.find? natSuccName = some succ := by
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
  obtain ⟨zeroMember, succMember, _⟩ := checked.native_constructors hw.nodeStorage hw.levelStorage pin.reads injective
    ((pins version).packageLayout reference loaded) member
  obtain ⟨zero, _, hz, _, _⟩ := package.declarations natZeroName zeroMember
  obtain ⟨succ, _, hs, _, _⟩ := package.declarations natSuccName succMember
  exact ⟨zero, succ, hz, hs⟩

/-- Actual authorization selects the fixed-source interpretation of the
complete matched Nat block. No basis pin is required of the whole actual image. -/
theorem authorized_nat_basis {W : World} {R : Reading V}
    {sources : ∀ version, (pin : VersionReading version) → VersionCertificateSource pin}
    {clean : Name → Prop}
    (hc : ModelConstructionHypothesis sources R.image R.cval clean)
    (pins : ∀ version, SuccessfulLoaderCertificate version)
    (ha : Reader.NamesCoherent R.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    (rendered : Reader.NamesRendered R.env)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image)
    (gate : ∀ n, W.authorized n → native.authorized R.t R.env n = ok true)
    {n op} (authorized : W.authorized n) (operation : W.natOp n = some op) :
    NativeNatBasis R.image R.cval := by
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
  have natMember := checked.named_type_dependency hw.nodeStorage hw.levelStorage pin.reads injective member (layout.natDependency op)
  obtain ⟨zeroMember, succMember, _⟩ := checked.native_constructors hw.nodeStorage hw.levelStorage pin.reads injective layout member
  exact nativeNatBasis_of_conservative_support hc package
    (pins version).referenceLayout (pins version).natInductive natMember zeroMember succMember

/-- Conditional fixed-source replay and clean installed-block coverage supply
numeral observations. The exposure's clean owner comes from clean derivation
provenance, independently of its grading and declared-arity evidence. -/
theorem natObservation_of_authorization {W : World} {R : Reading V} {names en}
    {sources : ∀ version, (pin : VersionReading version) → VersionCertificateSource pin}
    {clean : Name → Prop}
    (world : WorldMatches W names en)
    (terms : R.t = en.t) (environment : R.env = en.env)
    (installed : InstalledInductiveModel R.image clean R.cval)
    (cleanParents : ConstructorOwnersClean R.image clean [natZeroName, natSuccName])
    (hc : ModelConstructionHypothesis sources R.image R.cval clean)
    (hR : ReadingMatches W R) (pins : ∀ version, SuccessfulLoaderCertificate version)
    (ha : Reader.NamesCoherent R.env)
    (hd : ∀ n s, (Spec.arenaData R.env.names)[n.val]? = some s →
      nbe.nat_op (alloc.sync.Arc.deref s) = ok (W.natOp n))
    (rendered : Reader.NamesRendered R.env)
    (hr : Spec.EnvironmentReads R.t R.env R.image)
    (hw : Spec.LookupCoherent R.t R.env R.image)
    (gate : ∀ n, W.authorized n → native.authorized R.t R.env n = ok true) :
    NatObservation W R := by
  have basis := fun {n op} auth operation =>
    authorized_nat_basis hc pins ha hd rendered hr hw gate (n := n) (op := op) auth operation
  constructor
  · intro n op auth operation φ k
    exact ⟨vnat k, (natDen_iff_vnat (basis auth operation) φ k _).mpr rfl⟩
  · intro n op auth operation φ k k' X hk hk'
    exact vnat_inj (((natDen_iff_vnat (basis auth operation) φ k X).mp hk).symm.trans
      ((natDen_iff_vnat (basis auth operation) φ k' X).mp hk'))
  · intro n op auth operation Δ θ k k' us es Z sibling arity _ typed _ numeral
    exact nat_ctor_observation world terms environment installed cleanParents
      (basis auth operation) hR hr hw sibling arity typed numeral

end Kernel.Proof.Native
