module

public import Proof.Spec.Model

@[expose] public section

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.Native

universe v
variable {V : Type v} [SetTheory V]

/-- Every constant and projection lookup already resolved in the actual
image retains exactly its declaration or projection entry in the auxiliary
image. In particular added declarations cannot shadow actual declarations. -/
structure LookupExtension (actual extended : Env) : Prop where
  constants : ∀ n ci, actual.find? n = some ci → extended.find? n = some ci
  projections : ∀ n i entry, actual.findProj? n i = some entry →
    extended.findProj? n i = some entry

/-- Syntactic resolution in the actual image, including the constructor
forms of literals. This is the closure condition needed to reflect auxiliary
interpretations back to the actual image. Free variables have no case. -/
inductive Resolved (image : Env) : Expr → Prop
  | bvar (i) : Resolved image (.bvar i)
  | sort (u) : Resolved image (.sort u)
  | const {n us ci} : image.find? n = some ci → Resolved image (.const n us)
  | app {f a} : Resolved image f → Resolved image a → Resolved image (.app f a)
  | lam {ty b} : Resolved image ty → Resolved image b → Resolved image (.lam ty b)
  | pi {ty b} : Resolved image ty → Resolved image b → Resolved image (.forallE ty b)
  | letE {ty val b} : Resolved image val → Resolved image b → Resolved image (.letE ty val b)
  | proj {n i e entry} : image.findProj? n i = some entry → Resolved image e →
      Resolved image (.proj n i e)
  | natLit {n} : Resolved image (natLitToConstructor n) → Resolved image (.lit (.natVal n))
  | strLit {s} : Resolved image (strLitToConstructor s) → Resolved image (.lit (.strVal s))

/-- Extending resolved lookups preserves all existing denotations, with the
same constant valuation and positional universe assignments. -/
theorem LookupExtension.denotes {actual extended : Env} (he : LookupExtension actual extended)
    {cval : Name → (Name → Nat) → V} {φ ρ e x}
    (h : Denotes cval actual φ ρ e x) : Denotes cval extended φ ρ e x := by
  induction h with
  | bvar => exact .bvar
  | sort => exact .sort
  | const hf hl => exact .const (he.constants _ _ hf) hl
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ ihA ihB => exact .lam ihA ihB
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | letE _ _ ihv ihb => exact .letE ihv ihb
  | proj_table ht _ ih => exact .proj_table (he.projections _ _ _ ht) ih
  | natLit _ ih => exact .natLit ih
  | strLit _ ih => exact .strLit ih

/-- The interpretation of a resolved actual term is independent of added
support declarations. Both directions preserve the same set value. -/
theorem LookupExtension.denotes_iff {actual extended : Env} (he : LookupExtension actual extended)
    {cval : Name → (Name → Nat) → V} {φ ρ e x} (hr : Resolved actual e) :
    Denotes cval extended φ ρ e x ↔ Denotes cval actual φ ρ e x := by
  refine ⟨fun h => ?_, he.denotes⟩
  induction h with
  | bvar => exact .bvar
  | sort => exact .sort
  | const hf hl =>
    cases hr with
    | const ha =>
      have hx := he.constants _ _ ha
      rw [hf] at hx
      cases Option.some.inj hx
      exact .const ha hl
  | app _ _ ihf iha => cases hr with | app hf ha => exact .app (ihf hf) (iha ha)
  | lam _ _ ihA ihB => cases hr with | lam hA hB => exact .lam (ihA hA) (fun x hx => ihB x hx hB)
  | pi _ _ ihA ihB => cases hr with | pi hA hB => exact .pi (ihA hA) (fun x hx => ihB x hx hB)
  | letE _ _ ihv ihb => cases hr with | letE hv hb => exact .letE (ihv hv) (ihb hb)
  | proj_table _ _ ih => cases hr with | proj ht he => exact .proj_table ht (ih he)
  | natLit _ ih => cases hr with | natLit h => exact .natLit (ih h)
  | strLit _ ih => cases hr with | strLit h => exact .strLit (ih h)

/-- Two valuations agree at every installed actual declaration, at every
universe assignment. Their auxiliary names may have unrelated values. -/
def ActualValuationAgreement (actual : Env)
    (auxiliary original : Name → (Name → Nat) → V) : Prop :=
  ∀ n ci, actual.find? n = some ci → ∀ φ, auxiliary n φ = original n φ

/-- Agreement on installed leaves preserves every actual denotation,
including literal expansions and locally bound universe assignments. -/
theorem ActualValuationAgreement.denotes {actual : Env}
    {auxiliary original : Name → (Name → Nat) → V}
    (agreement : ActualValuationAgreement actual auxiliary original) {φ ρ e x}
    (h : Denotes auxiliary actual φ ρ e x) : Denotes original actual φ ρ e x := by
  induction h with
  | bvar => exact .bvar
  | sort => exact .sort
  | const found length => rw [agreement _ _ found]; exact .const found length
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ ihA ihB => exact .lam ihA ihB
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | letE _ _ ihv ihb => exact .letE ihv ihb
  | proj_table ht _ ih => exact .proj_table ht ih
  | natLit _ ih => exact .natLit ih
  | strLit _ ih => exact .strLit ih

/-- The same installed-leaf agreement works in either direction. -/
theorem ActualValuationAgreement.symm {actual : Env}
    {auxiliary original : Name → (Name → Nat) → V}
    (agreement : ActualValuationAgreement actual auxiliary original) :
    ActualValuationAgreement actual original auxiliary :=
  fun n ci found φ => (agreement n ci found φ).symm

/-- Conditions supplied by the model-construction package for restricting an
auxiliary model. Actual declarations are retained as data, their resolved
lookups are conserved, and each clean actual type resolves using only the
actual image. Support declarations are fixed data for the selected pinned
version. Any same-name support declaration must be reused compatibly or
renamed in the auxiliary copy; replacing an actual lookup is forbidden. -/
structure RestrictionConditions (actual extended : Env) (clean : Name → Prop) : Prop
    extends LookupExtension actual extended where
  members : ∀ c ∈ actual.consts, c ∈ extended.consts
  types : ∀ c ∈ actual.consts, clean c.name → Resolved actual c.toConstantVal.type

/-- Append only support declarations whose names are absent from the actual
image. Actual projection tables precede support tables. Support templates
with incompatible occupied names must first be freshly placed. -/
noncomputable def supportExtension (actual support : Env) : Env :=
  ⟨actual.consts ++ support.consts.filter (fun c => (actual.find? c.name).isNone),
    actual.tables ++ support.tables⟩

/-- Appended support does not shadow any resolved actual constant. -/
theorem supportExtension_find {actual support : Env} {n : Name} {ci : ConstantInfo}
    (hf : actual.find? n = some ci) : (supportExtension actual support).find? n = some ci := by
  simp only [supportExtension, Env.find?, List.find?_append] at *
  rw [hf]
  rfl

/-- A same-name support declaration is ignored by the extension; its actual
lookup is retained, whether or not the support's syntax is compatible. -/
theorem supportExtension_clash {actual support : Env} {n : Name} {ci fixed : ConstantInfo}
    (ha : actual.find? n = some ci) (hs : support.find? n = some fixed) :
    (supportExtension actual support).find? n = some ci := supportExtension_find ha

/-- A missing actual name exposes the fixed support declaration, including
when other support names clash with unrelated actual declarations. -/
theorem supportExtension_find_missing {actual support : Env} {n : Name} {ci : ConstantInfo}
    (ha : actual.find? n = none) (hs : support.find? n = some ci) :
    (supportExtension actual support).find? n = some ci := by
  change ((actual.consts ++ support.consts.filter (fun c => (actual.find? c.name).isNone)).find?
    (fun c => c.name == n)) = some ci
  rw [List.find?_append]
  change (actual.find? n).or _ = some ci
  rw [ha]
  simp only [Option.none_or, List.find?_filter]
  have hp : (fun c : ConstantInfo => decide ((actual.find? c.name).isNone ∧ c.name == n)) =
      (fun c => c.name == n) := by
    funext c
    by_cases he : c.name = n
    · simp [he, ha]
    · simp [he]
  rw [hp]
  exact hs

/-- The append construction satisfies lookup conservation independently of
name clashes. Compatibility or fresh placement is needed separately to
supply the certificate's support lookups. -/
theorem supportExtension_lookups (actual support : Env) :
    LookupExtension actual (supportExtension actual support) where
  constants _ _ hf := supportExtension_find hf
  projections n i entry ht := by
    unfold Env.findProj? Env.findTable? at ht ⊢
    cases hf : actual.find? n with
    | none => simp only [hf, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ht; cases ht
    | some ci =>
      have hf' := supportExtension_find (support := support) hf
      simp only [hf, hf', Option.isSome_some, ↓reduceIte] at ht ⊢
      cases htbl : actual.tables.find? (fun t => t.structName == n) with
      | none => simp only [htbl] at ht; cases ht
      | some tbl =>
        have he : (supportExtension actual support).tables.find? (fun t => t.structName == n) =
            some tbl := by
          simp only [supportExtension, List.find?_append, htbl]
          rfl
        simpa only [htbl, he] using ht

/-- The model-construction package's only extra restriction premise for the
append construction is resolution of clean actual types. Membership and
lookup conservation follow from the construction itself. -/
theorem supportExtension_restriction (actual support : Env) (clean : Name → Prop)
    (ht : ∀ c ∈ actual.consts, clean c.name → Resolved actual c.toConstantVal.type) :
    RestrictionConditions actual (supportExtension actual support) clean where
  toLookupExtension := supportExtension_lookups actual support
  members _ hc := List.mem_append_left _ hc
  types := ht

/-- A specified valuation models the clean constants of an image. This is
`Spec.RelevantModel` with its valuation exposed, so restriction states that
the actual constants keep their exact values and memberships. The
model-construction package establishes this for its chosen interpretation of
the auxiliary image, under `RestrictionConditions`. It is not an extension
principle for arbitrary valuations or arbitrary added declarations. -/
def RelevantValuation (image : Env) (clean : Name → Prop)
    (cval : Name → (Name → Nat) → V) : Prop :=
  (∀ c ∈ image.consts, clean c.name → ∀ (φ : Name → Nat) (ρ : Nat → V),
    ∃ T, Denotes cval image φ ρ c.toConstantVal.type T ∧ cval c.name φ ∈ˢ T) ∧
  (∀ (φ : Name → Nat) (ρ : Nat → V) F,
    Denotes cval image φ ρ (.const falseName []) F → F = empty) ∧
  (∀ (u : Level) (φ : Name → Nat) (ρ : Nat → V) E A a b,
    Denotes cval image φ ρ (.const eqName [u]) E →
    A ∈ˢ univ (Level.eval φ u) → a ∈ˢ A → b ∈ˢ A →
    app (app (app E A) a) b = eqv a b)

/-- Changing only auxiliary values preserves the actual relevant model. -/
theorem RelevantValuation.congr {actual : Env} {clean : Name → Prop}
    {auxiliary original : Name → (Name → Nat) → V}
    (model : RelevantValuation actual clean auxiliary)
    (agreement : ActualValuationAgreement actual auxiliary original) :
    RelevantValuation actual clean original := by
  refine ⟨?_, ?_, ?_⟩
  · intro ci member hc φ ρ
    obtain ⟨T, reading, typed⟩ := model.1 ci member hc φ ρ
    have present : ∃ stored, actual.find? ci.name = some stored := by
      cases found : actual.find? ci.name with
      | some stored => exact ⟨stored, rfl⟩
      | none =>
        have absent := List.find?_eq_none.mp found ci member
        simp at absent
    obtain ⟨stored, found⟩ := present
    exact ⟨T, agreement.denotes reading, by rw [← agreement _ _ found]; exact typed⟩
  · intro φ ρ F reading
    exact model.2.1 φ ρ F (agreement.symm.denotes reading)
  · intro u φ ρ E A a b reading hA ha hb
    exact model.2.2 u φ ρ E A a b (agreement.symm.denotes reading) hA ha hb

/-- An auxiliary model restricts at its specified valuation. Every clean
actual type has exactly the same denotations and its constant remains a
member of that same type value. Lookup conservation explicitly forbids a
conflicting support declaration from replacing the actual declaration. -/
theorem RestrictionConditions.restrict_valuation {actual extended : Env} {clean : Name → Prop}
    (hr : RestrictionConditions actual extended clean) {cval : Name → (Name → Nat) → V}
    (hm : RelevantValuation extended clean cval) : RelevantValuation actual clean cval := by
  obtain ⟨hmem, hfalse, heq⟩ := hm
  refine ⟨?_, ?_, ?_⟩
  · intro c hc hclean φ ρ
    obtain ⟨T, hT, hC⟩ := hmem c (hr.members c hc) hclean φ ρ
    exact ⟨T, (hr.toLookupExtension.denotes_iff (hr.types c hc hclean)).mp hT, hC⟩
  · intro φ ρ F hF
    exact hfalse φ ρ F (hr.toLookupExtension.denotes hF)
  · intro u φ ρ E A a b hE hA ha hb
    exact heq u φ ρ E A a b (hr.toLookupExtension.denotes hE) hA ha hb

/-- An auxiliary relevant model restricts to the actual image without changing
any constant's value, its positional universe interpretation, or any clean
constant's type and membership. The model-construction package supplies
`RestrictionConditions`; no model of arbitrary extra support is inferred. -/
theorem relevantModel_restrict {actual extended : Env} {clean : Name → Prop}
    (hr : RestrictionConditions actual extended clean)
    (hm : Spec.RelevantModel V extended clean) : Spec.RelevantModel V actual clean := by
  obtain ⟨cval, hm⟩ := hm
  exact ⟨cval, hr.restrict_valuation hm⟩

end Kernel.Proof.Native
