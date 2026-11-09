import Proof.Spec.CleanModel
import Proof.Native.ModelConstruction

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction

universe v
variable {V : Type v} [SetTheory V]

/-- Assign freshly placed source leaves while preserving every actual
constant's value. Names not used by either image have the empty value. -/
noncomputable def supportValuation (actual source : Env) (place : Name → Name)
    (before sourceVal : Name → (Name → Nat) → V) (n : Name) (φ : Name → Nat) : V := by
  classical
  exact if (actual.find? n).isSome then before n φ else
    if h : ∃ original, (source.find? original).isSome ∧ place original = n then
      sourceVal (Classical.choose h) φ else empty

/-- Adding interpreted support preserves the complete actual valuation on
all installed names, including excluded constants. -/
theorem supportValuation_actual {actual source place before sourceVal n ci}
    (found : actual.find? n = some ci) (φ : Name → Nat) :
    supportValuation (V := V) actual source place before sourceVal n φ = before n φ := by
  simp [supportValuation, found]

/-- A fresh copy gets exactly the fixed source's leaf, with no choice of its
meaning from the actual input. Injective placement fixes the source identity. -/
theorem supportValuation_fresh {actual source place before sourceVal n ci}
    (injective : Function.Injective place) (sourceFound : source.find? n = some ci)
    (fresh : actual.find? (place n) = none) (φ : Name → Nat) :
    supportValuation (V := V) actual source place before sourceVal (place n) φ = sourceVal n φ := by
  have witness : ∃ original, (source.find? original).isSome ∧ place original = place n :=
    ⟨n, by simp [sourceFound], rfl⟩
  have chosen : Classical.choose witness = n := injective (Classical.choose_spec witness).2
  simp only [supportValuation, fresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    dite_eq_left witness, chosen]

/-- Positional value agreement for the part of a fixed source that native
authorization retains at actual names. Fresh leaves require no such premise. -/
def KeptSupportAgreement (actual source : Env) (members : List Name)
    (before sourceVal : Name → (Name → Nat) → V) : Prop :=
  ∀ n ∈ members, ∀ a b, actual.find? n = some a → source.find? n = some b →
    ∀ us φ, us.length = b.toConstantVal.levelParams.length →
      sourceVal n (Level.substFn φ b.toConstantVal.levelParams us) =
        before n (Level.substFn φ a.toConstantVal.levelParams us)

/-- The exact structural projection handoff for placing a fixed source.
It concerns only availability of field positions, not their semantic values. -/
def PlacedSupportProjections (actual source extended : Env) (members : List Name) : Prop :=
  ∀ n i entry, source.findProj? n i = some entry →
    ∃ copied, extended.findProj? (Native.versionSupportPlacement actual members n) i = some copied

/-- Actual matched leaves and the interpreted fresh copies jointly give
the fixed-source agreement consumed by native certificate transport. -/
theorem fixedSupport_interpretation {version : Native.ReferenceVersion}
    (pins : Native.VersionReading version) (actual : Env) (members : List Name)
    (before sourceVal : Name → (Name → Nat) → V)
    (package : Native.PackageReading actual pins.image members)
    (kept : KeptSupportAgreement actual pins.image members before sourceVal)
    (projections : PlacedSupportProjections actual pins.image
      (Native.versionSupportExtension pins actual members) members) :
    Native.SupportInterpretation pins.image (Native.versionSupportExtension pins actual members)
      (Native.versionSupportPlacement actual members) sourceVal
      (supportValuation actual pins.image (Native.versionSupportPlacement actual members) before sourceVal) where
  constants n ci found := by
    classical
    by_cases hn : n ∈ members
    · obtain ⟨a, b, ha, hb, same⟩ := package n hn
      have eq : b = ci := Option.some.inj (hb.symm.trans found)
      subst b
      have placed : Native.versionSupportPlacement actual members n = n :=
        Native.supportPlacement_kept _ members hn
      refine ⟨a, ?_, same.1, ?_⟩
      · rw [placed]
        exact Native.versionSupportExtension_actual pins actual members ha
      · intro us φ hu
        rw [placed, supportValuation_actual ha]
        exact kept n hn a ci ha found us φ hu
    · have absent : actual.find? (Native.versionSupportPlacement actual members n) = none := by
        have fresh := Native.supportPlacement_fresh (actual.consts.map ConstantInfo.name) members hn
        cases h : actual.find? (Native.versionSupportPlacement actual members n) with
        | none => rfl
        | some a => exact (fresh (List.mem_map.mpr ⟨a, Env.find?_mem h, Env.find?_name h⟩)).elim
      refine ⟨Native.renameSupportDecl (Native.versionSupportPlacement actual members) ci,
        Native.versionSupportExtension_fresh pins actual members found hn, ?_, ?_⟩
      · rw [Native.renameSupportDecl_params]
      · intro us φ _
        rw [Native.renameSupportDecl_params]
        exact (supportValuation_fresh (place := Native.versionSupportPlacement actual members)
          (Native.supportPlacement_injective _ members) found absent _).symm
  projections := projections

/-- Preserving all resolved leaves preserves a clean model whenever its
clean declaration types use only resolved names. Public `False` and equality
laws are retained at the same stored declarations. -/
theorem relevantValuation_congr {image : Env} {clean : Name → Prop}
    {before after : Name → (Name → Nat) → V}
    (model : Native.RelevantValuation image clean before)
    (types : ∀ ci ∈ image.consts, clean ci.name →
      ExprSupported (fun n => (image.find? n).isSome) ci.toConstantVal.type)
    (values : ∀ n ci, image.find? n = some ci → ∀ φ, before n φ = after n φ) :
    Native.RelevantValuation image clean after := by
  have agreement : InterpretationAgreement image image (fun n => (image.find? n).isSome) before after := by
    refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, ?_⟩
    intro n hn φ
    cases h : image.find? n with
    | none => simp [h] at hn
    | some ci => exact values n ci h φ
  refine ⟨?_, ?_, ?_⟩
  · intro ci hci hc φ ρ
    obtain ⟨T, reading, member⟩ := model.1 ci hci hc φ ρ
    have present : (image.find? ci.name).isSome := by
      cases h : image.find? ci.name with
      | none => have absent := List.find?_eq_none.mp h ci hci; simp at absent
      | some ci => rfl
    exact ⟨T, agreement.denotes reading (types ci hci hc), by rw [← agreement.values ci.name present φ]; exact member⟩
  · intro φ ρ F reading
    have support : ExprSupported (fun n => (image.find? n).isSome) (.const falseName []) := by
      intro n hn
      cases hn
      cases reading with | const hf _ => simp [hf]
    exact model.2.1 φ ρ F (agreement.symm.denotes reading support)
  · intro u φ ρ E A a b reading hA ha hb
    have support : ExprSupported (fun n => (image.find? n).isSome) (.const eqName [u]) := by
      intro n hn
      cases hn
      cases reading with | const hf _ => simp [hf]
    exact model.2.2 u φ ρ E A a b (agreement.symm.denotes reading support) hA ha hb

/-- Fresh-support values can be filled in without changing the actual
public clean model. -/
theorem relevantValuation_support {actual source place clean}
    {before sourceVal : Name → (Name → Nat) → V}
    (model : Native.RelevantValuation actual clean before)
    (types : ∀ ci ∈ actual.consts, clean ci.name →
      ExprSupported (fun n => (actual.find? n).isSome) ci.toConstantVal.type) :
    Native.RelevantValuation actual clean (supportValuation actual source place before sourceVal) :=
  relevantValuation_congr model types (fun _ _ hf φ => (supportValuation_actual hf φ).symm)

/-- Interpreting fresh support retains parameter locality at every actual
declaration, because its value is unchanged at every assignment. -/
theorem supportValuation_parameterLocal {actual source place}
    {before sourceVal : Name → (Name → Nat) → V}
    (locality : ∀ n ci, actual.find? n = some ci → ∀ φ ψ : Name → Nat,
      (∀ p ∈ ci.toConstantVal.levelParams, φ p = ψ p) → before n φ = before n ψ) :
    ∀ n ci, actual.find? n = some ci → ∀ φ ψ : Name → Nat,
      (∀ p ∈ ci.toConstantVal.levelParams, φ p = ψ p) →
      supportValuation actual source place before sourceVal n φ =
        supportValuation actual source place before sourceVal n ψ := by
  intro n ci found φ ψ same
  rw [supportValuation_actual found, supportValuation_actual found]
  exact locality n ci found φ ψ same

/-- Fresh numeric placement cannot introduce a previously absent structural
reserved name. Matched names already occur in the actual package. -/
theorem fixedSupport_reserved {version : Native.ReferenceVersion}
    (pins : Native.VersionReading version) {actual : Env} {members : List Name}
    (package : Native.PackageReading actual pins.image members) {reserved : Name}
    (nonNumeric : ∀ p k, Name.num p k ≠ reserved) :
    (Native.versionSupportExtension pins actual members).find? reserved = actual.find? reserved := by
  classical
  cases found : actual.find? reserved with
  | some ci => exact Native.versionSupportExtension_actual pins actual members found
  | none =>
    have absent : (Native.renameSupportEnv (Native.versionSupportPlacement actual members)
        pins.image).find? reserved = none := by
      apply List.find?_eq_none.mpr
      intro ci member
      obtain ⟨original, _, rfl⟩ := List.mem_map.mp member
      intro equal
      have named : Native.versionSupportPlacement actual members original.name = reserved := by
        simpa only [Native.renameSupportDecl_name, beq_iff_eq] using equal
      by_cases kept : original.name ∈ members
      · have placed : Native.versionSupportPlacement actual members original.name = original.name :=
          Native.supportPlacement_kept _ members kept
        rw [placed] at named
        obtain ⟨actualDecl, _, present, _, _⟩ := package original.name kept
        rw [named, found] at present
        cases present
      · exact nonNumeric original.name _ (by simpa [Native.versionSupportPlacement,
          Native.supportPlacement, kept] using named)
    simp only [Native.versionSupportExtension, Native.supportExtension, Env.find?,
      List.find?_append]
    change (actual.find? reserved).or _ = none
    rw [found, Option.none_or]
    apply List.find?_eq_none.mpr
    intro ci member
    exact List.find?_eq_none.mp absent ci (List.mem_of_mem_filter member)

/-- A conservative extension preserves a clean model when every clean name
is already actual and the two public reserved lookups are unchanged. -/
theorem relevantValuation_extension {actual support : Env} {clean : Name → Prop}
    {cval : Name → (Name → Nat) → V}
    (model : Native.RelevantValuation actual clean cval)
    (installed : ∀ n, clean n → (actual.find? n).isSome)
    (reserved : ∀ n ∈ [falseName, eqName],
      (Native.supportExtension actual support).find? n = actual.find? n) :
    Native.RelevantValuation (Native.supportExtension actual support) clean cval := by
  have extension := Native.supportExtension_lookups actual support
  refine ⟨?_, ?_, ?_⟩
  · intro ci member hc φ ρ
    rcases List.mem_append.mp member with original | copied
    · obtain ⟨T, reading, typed⟩ := model.1 ci original hc φ ρ
      exact ⟨T, extension.denotes reading, typed⟩
    · have absent := (List.mem_filter.mp copied).2
      have present := installed ci.name hc
      simp_all
  · intro φ ρ F reading
    cases reading with
    | const hf hl =>
      rw [reserved falseName (by simp)] at hf
      exact model.2.1 φ ρ _ (.const hf hl)
  · intro u φ ρ E A a b reading hA ha hb
    cases reading with
    | const hf hl =>
      rw [reserved eqName (by simp)] at hf
      exact model.2.2 u φ ρ _ A a b (.const hf hl) hA ha hb

/-- A fixed matching package admits an interpreted conservative support
extension once its kept leaves agree. The actual clean model and every
actual constant value are preserved; fresh support has its source meaning. -/
theorem fixedSupport_model {version : Native.ReferenceVersion}
    (pins : Native.VersionReading version) (actual : Env) (members : List Name)
    (before sourceVal : Name → (Name → Nat) → V) (clean : Name → Prop)
    (model : Native.RelevantValuation actual clean before)
    (types : ∀ ci ∈ actual.consts, clean ci.name →
      ExprSupported (fun n => (actual.find? n).isSome) ci.toConstantVal.type)
    (installed : ∀ n, clean n → (actual.find? n).isSome)
    (package : Native.PackageReading actual pins.image members)
    (kept : KeptSupportAgreement actual pins.image members before sourceVal)
    (projections : PlacedSupportProjections actual pins.image
      (Native.versionSupportExtension pins actual members) members) :
    let after := supportValuation actual pins.image (Native.versionSupportPlacement actual members) before sourceVal
    Native.RelevantValuation (Native.versionSupportExtension pins actual members) clean after ∧
      Native.SupportInterpretation pins.image (Native.versionSupportExtension pins actual members)
        (Native.versionSupportPlacement actual members) sourceVal after := by
  refine ⟨relevantValuation_extension (relevantValuation_support model types) installed ?_,
    fixedSupport_interpretation pins actual members before sourceVal package kept projections⟩
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · exact fixedSupport_reserved pins package (fun _ _ h => by cases h)
  · exact fixedSupport_reserved pins package (fun _ _ h => by cases h)

end Kernel.Proof.ModelConstruction
