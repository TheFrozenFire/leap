import Proof.Spec.CleanDerivation
import Proof.Native.Restriction
import Proof.Native.PackageReading
import Proof.Nbe.Contracts

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction

universe v
variable {V : Type v} [SetTheory V]

/-- Expression support qualified by an arbitrary permitted set of names. -/
def ExprSupported (allowed : Name → Prop) (e : Expr) : Prop :=
  ∀ n, Spec.ExprUses e n → allowed n

/-- Exact lookup and value agreement on the names an expression may use. -/
structure InterpretationAgreement (source target : Env) (allowed : Name → Prop)
    (before after : Name → (Name → Nat) → V) : Prop where
  constants : ∀ n, allowed n → source.find? n = target.find? n
  projections : ∀ n, allowed n → ∀ i, source.findProj? n i = target.findProj? n i
  values : ∀ n, allowed n → ∀ φ, before n φ = after n φ

omit [SetTheory V] in
/-- Agreement on permitted names is symmetric. -/
theorem InterpretationAgreement.symm {source target allowed}
    {before after : Name → (Name → Nat) → V}
    (h : InterpretationAgreement source target allowed before after) :
    InterpretationAgreement target source allowed after before where
  constants n hn := (h.constants n hn).symm
  projections n hn i := (h.projections n hn i).symm
  values n hn φ := (h.values n hn φ).symm

/-- Altering excluded values or lookups preserves all denotations of a
supported expression, including recursive natural/string literal expansion. -/
theorem InterpretationAgreement.denotes {source target allowed}
    {before after : Name → (Name → Nat) → V}
    (h : InterpretationAgreement source target allowed before after)
    {φ ρ e x} (hd : Denotes before source φ ρ e x)
    (hs : ExprSupported allowed e) : Denotes after target φ ρ e x := by
  induction hd with
  | bvar => exact .bvar
  | sort => exact .sort
  | @const ρ n us ci hf hl =>
    rw [h.values n (hs n .const)]
    exact .const ((h.constants n (hs n .const)).symm.trans hf) hl
  | app _ _ ihf iha =>
    exact .app (ihf fun n hn => hs n (.appLeft hn)) (iha fun n hn => hs n (.appRight hn))
  | lam _ _ ihA ihB =>
    exact .lam (ihA fun n hn => hs n (.lamType hn))
      (fun x hx => ihB x hx fun n hn => hs n (.lamBody hn))
  | pi _ _ ihA ihB =>
    exact .pi (ihA fun n hn => hs n (.piType hn))
      (fun x hx => ihB x hx fun n hn => hs n (.piBody hn))
  | letE _ _ ihv ihb =>
    exact .letE (ihv fun n hn => hs n (.letValue hn)) (ihb fun n hn => hs n (.letBody hn))
  | @proj_table ρ n i e entry P ht _ ih =>
    exact .proj_table ((h.projections n (hs n .projName) i).symm.trans ht)
      (ih fun m hm => hs m (.projArg hm))
  | natLit _ ih => exact .natLit (ih fun n hn => hs n (.nat hn))
  | strLit _ ih => exact .strLit (ih fun n hn => hs n (.str hn))

/-- Denotation equivalence needs agreement only on the expression's support. -/
theorem InterpretationAgreement.denotes_iff {source target allowed}
    {before after : Name → (Name → Nat) → V}
    (h : InterpretationAgreement source target allowed before after)
    {φ ρ e x} (hs : ExprSupported allowed e) :
    Denotes before source φ ρ e x ↔ Denotes after target φ ρ e x :=
  ⟨fun hd => h.denotes hd hs, fun hd => h.symm.denotes hd hs⟩

/-- The clean sub-environment retains declaration order and projection tables.
The environment's declaration gate hides tables for removed structures. -/
noncomputable def cleanEnvironment (image : Env) (clean : Name → Prop) : Env := by
  classical
  exact ⟨image.consts.filter (fun ci => decide (clean ci.name)), image.tables⟩

/-- A clean declaration retains its exact first lookup in the sub-environment. -/
theorem cleanEnvironment_find {image : Env} {clean : Name → Prop} {n}
    (hc : clean n) : (cleanEnvironment image clean).find? n = image.find? n := by
  classical
  unfold cleanEnvironment Env.find?
  rw [List.find?_filter]
  congr 1
  funext ci
  by_cases hn : ci.name = n
  · simp [hn, hc]
  · simp [hn]

/-- Projection lookups of clean structures retain their exact entries. -/
theorem cleanEnvironment_proj {image : Env} {clean : Name → Prop} {n}
    (hc : clean n) (i : Nat) :
    (cleanEnvironment image clean).findProj? n i = image.findProj? n i := by
  unfold Env.findProj? Env.findTable?
  rw [cleanEnvironment_find hc]
  rfl

/-- The canonical equality value at an arbitrary universe. -/
noncomputable def equalityValue (u : Nat) : V :=
  lamV (univ u) fun A => lamV A fun a => lamV A fun b => eqv a b

/-- Canonical equality computes on fitting arguments. -/
theorem equalityValue_apply {u : Nat} {A a b : V}
    (hA : A ∈ˢ univ u) (ha : a ∈ˢ A) (hb : b ∈ˢ A) :
    app (app (app (equalityValue u) A) a) b = eqv a b := by
  unfold equalityValue
  rw [app_lamV hA, app_lamV ha, app_lamV hb]

/-- Complete a clean valuation at excluded names. `False` and `Eq` satisfy the
public laws without any declaration-shape or membership requirement; equality
uses the actual declaration's positional universe parameter. -/
noncomputable def completeValuation (image : Env) (clean : Name → Prop)
    (seed : Name → (Name → Nat) → V) (n : Name) (φ : Name → Nat) : V := by
  classical
  exact if clean n then seed n φ else if n = falseName then empty else if n = eqName then
    match image.find? n with
    | some ci => match ci.toConstantVal.levelParams with
      | [p] => equalityValue (φ p)
      | _ => empty
    | none => empty
    else empty

/-- Completion leaves every clean value unchanged. -/
theorem completeValuation_clean {image clean seed n} (hc : clean n) (φ : Name → Nat) :
    completeValuation (V := V) image clean seed n φ = seed n φ := by
  simp [completeValuation, hc]

/-- The clean sub-environment and the completed full environment agree on
all clean lookups and constant values. -/
theorem cleanEnvironment_agreement (image : Env) (clean : Name → Prop)
    (seed : Name → (Name → Nat) → V) :
    InterpretationAgreement (cleanEnvironment image clean) image clean seed
      (completeValuation image clean seed) where
  constants _ hc := cleanEnvironment_find hc
  projections _ hc := cleanEnvironment_proj hc
  values _ hc φ := (completeValuation_clean hc φ).symm

/-- A model of the dependency-closed clean sub-environment extends to the
whole image. Excluded declarations need no type membership; the unconditional
public `False` and equality laws are supplied by completion. -/
theorem complete_clean_model {image : Env} {clean : Name → Prop}
    {seed : Name → (Name → Nat) → V}
    (model : Native.RelevantValuation (cleanEnvironment image clean) clean seed)
    (types : ∀ ci ∈ image.consts, clean ci.name → ExprSupported clean ci.toConstantVal.type) :
    Native.RelevantValuation image clean (completeValuation image clean seed) := by
  classical
  have agreement := cleanEnvironment_agreement image clean seed
  refine ⟨?_, ?_, ?_⟩
  · intro ci hci hc φ ρ
    have member : ci ∈ (cleanEnvironment image clean).consts := by
      simp only [cleanEnvironment, List.mem_filter, decide_eq_true_eq]
      exact ⟨hci, hc⟩
    obtain ⟨T, reading, typed⟩ := model.1 ci member hc φ ρ
    exact ⟨T, agreement.denotes reading (types ci hci hc), by
      simpa only [completeValuation_clean hc] using typed⟩
  · intro φ ρ F reading
    by_cases hc : clean falseName
    · exact model.2.1 φ ρ F (agreement.symm.denotes reading fun n hn => by cases hn; exact hc)
    · cases reading with
      | const hf hl => simp [completeValuation, hc]
  · intro u φ ρ E A a b reading hA ha hb
    by_cases hc : clean eqName
    · exact model.2.2 u φ ρ E A a b
        (agreement.symm.denotes reading fun n hn => by cases hn; exact hc) hA ha hb
    · cases reading with
      | @const _ _ _ ci hf hl =>
        cases hp : ci.toConstantVal.levelParams with
        | nil => simp [hp] at hl
        | cons p ps =>
          have emptyTail : ps = [] := by simpa [hp] using hl.symm
          subst ps
          have separate : eqName ≠ falseName := by decide
          simpa [completeValuation, hc, separate, hf, hp, Level.substFn] using
            (equalityValue_apply hA ha hb)

/-- The empty clean sub-environment has no type-membership obligation. -/
theorem clean_model_empty (clean : Name → Prop) :
    Native.RelevantValuation Env.empty clean (fun _ _ => (empty : V)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Env.empty]
  · intro φ ρ F h
    cases h with | const hf _ => simp [Env.find?, Env.empty] at hf
  · intro u φ ρ E A a b h
    cases h with | const hf _ => simp [Env.find?, Env.empty] at hf

/-- If no stored declaration is clean, completion constructs a model even
when the image contains arbitrary excluded axioms and reserved-name clashes. -/
theorem model_without_clean_constants (image : Env) (clean : Name → Prop)
    (excluded : ∀ ci ∈ image.consts, ¬ clean ci.name) : Spec.RelevantModel V image clean := by
  classical
  have noConstants : (cleanEnvironment image clean).consts = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro ci hc
    simp only [cleanEnvironment, List.mem_filter, decide_eq_true_eq] at hc
    exact excluded ci hc.1 hc.2
  have base : Native.RelevantValuation (cleanEnvironment image clean) clean
      (fun _ _ => (empty : V)) := by
    refine ⟨?_, ?_, ?_⟩
    · simp [noConstants]
    · intro φ ρ F h
      cases h with | const hf _ => simp [Env.find?, noConstants] at hf
    · intro u φ ρ E A a b h
      cases h with | const hf _ => simp [Env.find?, noConstants] at hf
  exact ⟨_, complete_clean_model base (fun ci hci hc => (excluded ci hci hc).elim)⟩

/-- A prefix carries clean memberships and exact resolution of the types on
which those memberships depend. Native equations and block laws are separate
model invariants. -/
structure CleanPrefix (image : Env) (clean : Name → Prop)
    (cval : Name → (Name → Nat) → V) : Prop where
  typeSupport : ∀ ci ∈ image.consts, clean ci.name →
    ExprSupported (fun n => (image.find? n).isSome) ci.toConstantVal.type
  membership : ∀ ci ∈ image.consts, clean ci.name → ∀ φ ρ,
    ∃ T, Denotes cval image φ ρ ci.toConstantVal.type T ∧ cval ci.name φ ∈ˢ T

/-- Empty-prefix initialization does not choose members of any type. -/
theorem CleanPrefix.empty (clean : Name → Prop) :
    CleanPrefix Env.empty clean (fun _ _ => (empty : V)) where
  typeSupport := by simp [Env.empty]
  membership := by simp [Env.empty]

/-- Insert a declaration while retaining the already constructed projection
tables. Inductive blocks install their own tables in their block step. -/
def consDeclaration (image : Env) (ci : ConstantInfo) : Env :=
  ⟨ci :: image.consts, image.tables⟩

/-- Choose a value for the newly inserted structural name. -/
noncomputable def extendValuation (before : Name → (Name → Nat) → V)
    (newName : Name) (value : (Name → Nat) → V) (n : Name) (φ : Name → Nat) : V :=
  if n = newName then value φ else before n φ

omit [SetTheory V] in
/-- A fresh declaration does not affect any resolved prefix expression. -/
theorem consDeclaration_agreement {image : Env} {ci : ConstantInfo}
    (fresh : image.find? ci.name = none) (before : Name → (Name → Nat) → V)
    (value : (Name → Nat) → V) :
    InterpretationAgreement image (consDeclaration image ci)
      (fun n => (image.find? n).isSome) before (extendValuation before ci.name value) := by
  have distinct : ∀ n, (image.find? n).isSome → n ≠ ci.name := by
    intro n hn he
    simp [he, fresh] at hn
  have constants : ∀ n, (image.find? n).isSome →
      image.find? n = (consDeclaration image ci).find? n := by
    intro n hn
    simp [consDeclaration, Env.find?, Ne.symm (distinct n hn)]
  refine ⟨constants, ?_, ?_⟩
  · intro n hn i
    unfold Env.findProj? Env.findTable?
    rw [← constants n hn]
    rfl
  · intro n hn φ
    simp [extendValuation, distinct n hn]

/-- Semantic evidence for an ordinary clean declaration's chosen value.
Type/value denotations are in the existing prefix, not in the model being
constructed. A checked definition supplies `typed` by interpreting its body;
approved axioms require their validated signatures and basis interpretations. -/
structure OrdinaryValue (image : Env) (ci : ConstantInfo)
    (before : Name → (Name → Nat) → V) (value : (Name → Nat) → V) : Prop where
  typeSupport : ExprSupported (fun n => (image.find? n).isSome) ci.toConstantVal.type
  typed : ∀ φ ρ, ∃ T, Denotes before image φ ρ ci.toConstantVal.type T ∧ value φ ∈ˢ T

/-- An ordinary declaration extends the clean prefix from semantic evidence
in the previous prefix. An excluded declaration needs no membership evidence. -/
theorem CleanPrefix.cons {image : Env} {clean : Name → Prop}
    {before : Name → (Name → Nat) → V} {ci : ConstantInfo} {value : (Name → Nat) → V}
    (prior : CleanPrefix image clean before) (fresh : image.find? ci.name = none)
    (checked : clean ci.name → OrdinaryValue image ci before value) :
    CleanPrefix (consDeclaration image ci) clean (extendValuation before ci.name value) := by
  have agreement := consDeclaration_agreement fresh before value
  have resolves : ∀ n, (image.find? n).isSome → ((consDeclaration image ci).find? n).isSome := by
    intro n hn
    rw [← agreement.constants n hn]
    exact hn
  have oldNames : ∀ old ∈ image.consts, old.name ≠ ci.name := by
    intro old hold same
    have absent := List.find?_eq_none.mp fresh old hold
    simp [same] at absent
  refine ⟨?_, ?_⟩
  · intro stored hs hc n hn
    rcases List.mem_cons.mp hs with rfl | hs
    · exact resolves n ((checked hc).typeSupport n hn)
    · exact resolves n (prior.typeSupport stored hs hc n hn)
  · intro stored hs hc φ ρ
    rcases List.mem_cons.mp hs with rfl | hs
    · obtain ⟨T, reading, typed⟩ := (checked hc).typed φ ρ
      exact ⟨T, agreement.denotes reading (checked hc).typeSupport, by
        simpa [extendValuation] using typed⟩
    · obtain ⟨T, reading, typed⟩ := prior.membership stored hs hc φ ρ
      exact ⟨T, agreement.denotes reading (prior.typeSupport stored hs hc), by
        simpa [extendValuation, oldNames stored hs] using typed⟩

/-- Completion makes excluded values parameter-local automatically. Only the
clean part of the seed valuation needs a locality proof. -/
theorem completeValuation_parameterLocal {image : Env} {clean : Name → Prop}
    {seed : Name → (Name → Nat) → V}
    (locality : ∀ n ci, image.find? n = some ci → clean n → ∀ φ ψ : Name → Nat,
      (∀ p ∈ ci.toConstantVal.levelParams, φ p = ψ p) → seed n φ = seed n ψ) :
    ∀ n ci, image.find? n = some ci → ∀ φ ψ : Name → Nat,
      (∀ p ∈ ci.toConstantVal.levelParams, φ p = ψ p) →
      completeValuation image clean seed n φ = completeValuation image clean seed n ψ := by
  classical
  intro n ci lookup φ ψ hp
  by_cases hc : clean n
  · simpa only [completeValuation_clean hc] using locality n ci lookup hc φ ψ hp
  · by_cases hfalse : n = falseName
    · simp only [completeValuation, ite_eq_right hc, ite_eq_left hfalse]
    · by_cases heq : n = eqName
      · simp only [completeValuation, ite_eq_right hc, ite_eq_right hfalse, ite_eq_left heq, lookup]
        cases params : ci.toConstantVal.levelParams with
        | nil => rfl
        | cons p ps =>
          cases ps with
          | nil =>
            change equalityValue (V := V) (φ p) = equalityValue (ψ p)
            rw [hp p (by simp [params])]
          | cons q qs => rfl
      · simp [completeValuation, hc, hfalse, heq]

/-- A block's least-fixed-point laws survive changing constant values away
from its member and constructor names. -/
theorem BlockModelAtValuation.congr {before after : Name → (Name → Nat) → V}
    {names : List Name} {data : Model.BlockData V}
    (block : BlockModelAtValuation before names data)
    (members : ∀ i, i < data.k → ∀ φ, before (data.memberName i) φ = after (data.memberName i) φ)
    (constructors : ∀ c, c < data.N → ∀ (j : Nat) (ctor : ConstantVal × Nat), (data.ctorsM c)[j]? = some ctor →
      ∀ φ, before ctor.1.name φ = after ctor.1.name φ) :
    BlockModelAtValuation after names data where
  names := block.names
  idxOk := block.idxOk
  maps := block.maps
  fitAcc := block.fitAcc
  fibre := block.fibre
  leaf i hi φ ρ args indices ha hx := by
    rw [← members i hi φ]
    exact block.leaf i hi φ ρ args indices ha hx
  ctor c hc j ctor hj φ ρ args fields ha hf := by
    rw [← constructors c hc j ctor hj φ]
    exact block.ctor c hc j ctor hj φ ρ args fields ha hf
  resIdxFit := block.resIdxFit
  carrier := block.carrier
  mkZero := block.mkZero
  mkInj := block.mkInj

/-- Completing excluded constants retains every clean block's generic laws. -/
theorem BlockModelAtValuation.complete {image : Env} {clean : Name → Prop}
    {seed : Name → (Name → Nat) → V} {names : List Name} {data : Model.BlockData V}
    (block : BlockModelAtValuation seed names data)
    (members : ∀ i, i < data.k → clean (data.memberName i))
    (constructors : ∀ c, c < data.N → ∀ (j : Nat) (ctor : ConstantVal × Nat), (data.ctorsM c)[j]? = some ctor → clean ctor.1.name) :
    BlockModelAtValuation (completeValuation image clean seed) names data :=
  block.congr (fun i hi φ => (completeValuation_clean (members i hi) φ).symm)
    (fun c hc j ctor hj φ => (completeValuation_clean (constructors c hc j ctor hj) φ).symm)

/-- Empty-history inductive coverage has no global reserved-name pin premise. -/
noncomputable def installedInductiveModel_empty (clean : Name → Prop) :
    InstalledInductiveModel Env.empty clean (fun _ _ => (empty : V)) where
  checked := Env.empty
  enrichment := ⟨fun _ => rfl, fun _ _ => rfl⟩
  acval := fun _ _ => .const .empty [0]
  closed := by intros; trivial
  agrees := by intros; rfl
  lfpBlocks := []
  coverage := by intro n cv caps hf; simp [Env.find?, Env.empty] at hf

/-- One ordinary declaration and its uniform value at universe assignments. -/
abbrev OrdinaryDeclaration (V : Type v) := ConstantInfo × ((Name → Nat) → V)

/-- The mathematical declaration-order construction for ordinary constants. -/
noncomputable def ordinaryStep (state : Env × (Name → (Name → Nat) → V))
    (input : OrdinaryDeclaration V) : Env × (Name → (Name → Nat) → V) :=
  (consDeclaration state.1 input.1, extendValuation state.2 input.1.name input.2)

/-- Each ordinary step is fresh and its clean value is justified in the
prefix preceding it. Neither clause assumes a model of the resulting image. -/
def OrdinaryStepReady (clean : Name → Prop) (state : Env × (Name → (Name → Nat) → V))
    (input : OrdinaryDeclaration V) : Prop :=
  state.1.find? input.1.name = none ∧
    (clean input.1.name → OrdinaryValue state.1 input.1 state.2 input.2)

/-- Induction over an ordinary declaration sequence preserves every clean
membership. The named semantic inputs are required at their actual prefix,
so later declarations cannot justify an earlier constant's chosen value. -/
theorem construct_ordinary_sequence (inputs : List (OrdinaryDeclaration V))
    (initial : Env × (Name → (Name → Nat) → V)) (clean : Name → Prop)
    (base : CleanPrefix initial.1 clean initial.2)
    (ready : ∀ i input, inputs[i]? = some input →
      OrdinaryStepReady clean ((inputs.take i).foldl ordinaryStep initial) input) :
    CleanPrefix (inputs.foldl ordinaryStep initial).1 clean
      (inputs.foldl ordinaryStep initial).2 := by
  induction inputs generalizing initial with
  | nil => exact base
  | cons input rest ih =>
    have first := ready 0 input (by simp)
    have step : CleanPrefix (ordinaryStep initial input).1 clean (ordinaryStep initial input).2 :=
      base.cons first.1 first.2
    apply ih (ordinaryStep initial input) step
    intro i item lookup
    have later := ready (i + 1) item (by simpa using lookup)
    simpa only [List.take_succ_cons, List.foldl_cons] using later

/-- The declaration reading needed for semantic constant membership. It links
both the formal parameters and the stored type; `ReadingMatches.decls` alone
records only the parameters. Complete arena declaration readings supply it. -/
def DeclarationTypeReading (W : Nbe.World) (R : Nbe.Reading V) : Prop :=
  ∀ n d, W.decl n = some d → ∃ nm ci,
    Spec.CNameReads R.env n nm ∧ R.image.find? nm = some ci ∧
    ci.toConstantVal.levelParams = d.params ∧
    Spec.ExprReads R.t R.env Spec.noLocals d.ty ci.toConstantVal.type

/-- The public clean model supplies exactly the clean-gated constant-typing
law used by semantic checking. The other premise is representation evidence,
not an assumed semantic world or a constant-membership axiom. -/
theorem cleanConstTyped_of_relevantValuation {history W} {R : Nbe.Reading V}
    (model : Native.RelevantValuation R.image (Spec.Clean history) R.cval)
    (reading : DeclarationTypeReading W R) : CleanConstTyped history W R := by
  rintro n d us φ C T hd ⟨nm, hn, hc⟩ _ ⟨nm', ci', hn', hf', _, value⟩ typeDen
  obtain rfl := hn.functional hn'
  obtain ⟨nm'', ci, hn'', hf, params, typeRead⟩ := reading n d hd
  obtain rfl := hn.functional hn''
  rw [hf] at hf'
  cases Option.some.inj hf'
  have typeMeaning := (Nbe.readingAgrees typeRead).mp typeDen
  obtain ⟨S, hs, member⟩ := model.1 _ (Env.find?_mem hf) (by simpa only [Env.find?_name hf] using hc)
    (Nbe.substOf d.params us φ) (fun _ => pt)
  obtain rfl := Denotes_functional hs typeMeaning
  simpa only [value, params, Env.find?_name hf] using member

/-- Matching engine declarations and a complete image reading supply the
stored-type representation link used by clean constant typing. -/
theorem declarationTypeReading_of_world {W names engine} {R : Nbe.Reading V}
    (world : Nbe.StructuralWorldMatches W names engine)
    (terms : R.t = engine.t) (environment : R.env = engine.env)
    (image : Spec.EnvironmentReads engine.t engine.env R.image) : DeclarationTypeReading W R := by
  intro n d declared
  rcases world.decls n with ⟨raw, info, lookup, found, infoRead⟩ | ⟨_, absent⟩
  · have same : info = d := Option.some.inj (found.symm.trans declared)
    subst info
    obtain ⟨ci, read⟩ := Native.environment_declaration_readable image lookup
    obtain ⟨installed, invariant⟩ := world.installer
    have sameImage : installed = R.image := invariant.reading.functional image
    have coherent : Spec.LookupCoherent engine.t engine.env R.image := sameImage ▸ invariant.lookup
    have signature : Spec.ConstantValReads engine.t engine.env raw ci.toConstantVal := by
      cases read with
      | decl signature kind =>
        generalize hk : raw.kind = k at kind
        cases kind <;> exact signature
    have hn : Spec.CNameReads engine.env n ci.name := coherent.keys n raw lookup ▸ read.name
    refine ⟨ci.name, ci, ?_, (image.lookup_iff coherent hn).mpr ⟨raw, lookup, read⟩, ?_, ?_⟩
    · simpa only [environment] using hn
    · exact Spec.forall₂_functional (r := Spec.CNameReads engine.env)
        Spec.CNameReads.functional signature.params infoRead.params
    · simpa only [terms, environment, infoRead.ty] using signature.type
  · rw [declared] at absent
    cases absent

end Kernel.Proof.ModelConstruction
