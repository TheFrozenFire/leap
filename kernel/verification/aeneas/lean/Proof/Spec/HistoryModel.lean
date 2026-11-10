import Proof.Spec.DependencySyntax
import Proof.Spec.FixedSupport

open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction

universe u v
variable {V : Type v} [SetTheory V]

/-- A modeled declaration prefix and its chosen constant meanings. -/
structure HistoryModelState (V : Type v) where
  image : Env
  cval : Name → (Name → Nat) → V

/-- The empty declaration prefix. -/
noncomputable def HistoryModelState.empty : HistoryModelState V :=
  ⟨Env.empty, fun _ _ => ConLeche.SetTheory.empty⟩

/-- Installed constants in one declaration package, in its recorded order. -/
def packageConstants (entry : Spec.HistoryEntry) : List ConstantInfo :=
  entry.installed.map Spec.InstalledDecl.image

/-- Extend the chosen valuation at exactly the new package's names. -/
noncomputable def packageValuation (before : Name → (Name → Nat) → V)
    (entry : Spec.HistoryEntry) (values : Name → (Name → Nat) → V)
    (n : Name) (φ : Name → Nat) : V := by
  classical
  exact if n ∈ (packageConstants entry).map ConstantInfo.name then values n φ else before n φ

/-- A package installs its declarations together, and its canonical projection
entries are computed from all declarations available at that boundary. -/
noncomputable def historyModelStep (values : Spec.HistoryEntry → Name → (Name → Nat) → V)
    (before : HistoryModelState V) (entry : Spec.HistoryEntry) : HistoryModelState V :=
  let constants := before.image.consts ++ packageConstants entry
  ⟨⟨constants, Spec.projectionTables constants⟩, packageValuation before.cval entry (values entry)⟩

/-- Semantic evidence local to one installed package. Freshness and lookup
extension are representation facts. For definitions, membership is supplied
by the preceding prefix's sound checking; for mutually recursive blocks it
is supplied by the constructed block at these chosen leaves. No model of a
later prefix occurs in these premises. -/
structure PackageStepReady (clean : Name → Prop)
    (values : Spec.HistoryEntry → Name → (Name → Nat) → V)
    (before : HistoryModelState V) (entry : Spec.HistoryEntry) : Prop where
  fresh : ∀ ci ∈ packageConstants entry, before.image.find? ci.name = none
  lookups : Native.LookupExtension before.image (historyModelStep values before entry).image
  typeSupport : ∀ ci ∈ packageConstants entry, clean ci.name →
    ExprSupported (fun n => ((historyModelStep values before entry).image.find? n).isSome)
      ci.toConstantVal.type
  typed : ∀ ci ∈ packageConstants entry, clean ci.name → ∀ φ ρ,
    ∃ T, Denotes (historyModelStep values before entry).cval
      (historyModelStep values before entry).image φ ρ ci.toConstantVal.type T ∧
      values entry ci.name φ ∈ˢ T

/-- Package installation changes no previously resolved constant value. -/
theorem PackageStepReady.retains {clean values before entry}
    (ready : PackageStepReady (V := V) clean values before entry) {n ci}
    (found : before.image.find? n = some ci) (φ : Name → Nat) :
    (historyModelStep values before entry).cval n φ = before.cval n φ := by
  classical
  have absent : n ∉ (packageConstants entry).map ConstantInfo.name := by
    intro member
    obtain ⟨fresh, member, named⟩ := List.mem_map.mp member
    have missing := ready.fresh fresh member
    rw [named, found] at missing
    cases missing
  simp [historyModelStep, packageValuation, absent]

/-- All earlier denotations survive a package step, including projections
and literal expansions. Only names resolved in the preceding image need
valuation agreement. -/
theorem PackageStepReady.denotes {clean values before entry}
    (ready : PackageStepReady (V := V) clean values before entry) {φ ρ e x}
    (meaning : Denotes before.cval before.image φ ρ e x) :
    Denotes (historyModelStep values before entry).cval
      (historyModelStep values before entry).image φ ρ e x := by
  induction meaning with
  | bvar => exact .bvar
  | sort => exact .sort
  | @const ρ n us ci found arity =>
    rw [← ready.retains found]
    exact .const (ready.lookups.constants _ _ found) arity
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ ihA ihB => exact .lam ihA ihB
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | letE _ _ ihv ihb => exact .letE ihv ihb
  | proj_table found _ ih => exact .proj_table (ready.lookups.projections _ _ _ found) ih
  | natLit _ ih => exact .natLit ih
  | strLit _ ih => exact .strLit ih

/-- A simultaneous package step preserves earlier clean memberships and adds
exactly the new package's clean memberships. Excluded constants require no
inhabitant of their declared type. -/
theorem CleanPrefix.package {clean values before entry}
    (prior : CleanPrefix before.image clean before.cval)
    (ready : PackageStepReady (V := V) clean values before entry) :
    CleanPrefix (historyModelStep values before entry).image clean
      (historyModelStep values before entry).cval := by
  classical
  refine ⟨?_, ?_⟩
  · intro ci member hc n use
    rcases List.mem_append.mp member with old | new
    · have present := prior.typeSupport ci old hc n use
      cases found : before.image.find? n with
      | none => simp [found] at present
      | some declaration => simp [ready.lookups.constants _ _ found]
    · exact ready.typeSupport ci new hc n use
  · intro ci member hc φ ρ
    rcases List.mem_append.mp member with old | new
    · obtain ⟨T, meaning, typed⟩ := prior.membership ci old hc φ ρ
      have present : ∃ declaration, before.image.find? ci.name = some declaration := by
        cases found : before.image.find? ci.name with
        | none =>
          have absent := List.find?_eq_none.mp found ci old
          simp at absent
        | some declaration => exact ⟨declaration, rfl⟩
      obtain ⟨declaration, found⟩ := present
      exact ⟨T, ready.denotes meaning, by rw [ready.retains found]; exact typed⟩
    · obtain ⟨T, meaning, typed⟩ := ready.typed ci new hc φ ρ
      refine ⟨T, meaning, ?_⟩
      simpa only [historyModelStep, packageValuation, ite_eq_left
        (List.mem_map.mpr ⟨ci, new, rfl⟩)] using typed

/-- The declaration-order model construction, with one package value choice
per history entry. -/
noncomputable def historyModel (values : Spec.HistoryEntry → Name → (Name → Nat) → V)
    (history : Spec.DeclHistory) : HistoryModelState V :=
  history.foldl (historyModelStep values) .empty

/-- Local semantic package evidence suffices for the whole history's clean
memberships. The induction permits ordinary declarations, quotients, mutual
blocks and generated declarations in the same sequence. -/
theorem construct_history_prefix (history : Spec.DeclHistory) (clean : Name → Prop)
    (values : Spec.HistoryEntry → Name → (Name → Nat) → V)
    (ready : ∀ i entry, history[i]? = some entry →
      PackageStepReady clean values (historyModel values (history.take i)) entry) :
    CleanPrefix (historyModel values history).image clean (historyModel values history).cval := by
  suffices general : ∀ initial : HistoryModelState V,
      CleanPrefix initial.image clean initial.cval →
      (∀ i entry, history[i]? = some entry → PackageStepReady clean values
        ((history.take i).foldl (historyModelStep values) initial) entry) →
      CleanPrefix (history.foldl (historyModelStep values) initial).image clean
        (history.foldl (historyModelStep values) initial).cval from
    general .empty (CleanPrefix.empty clean) ready
  clear ready
  induction history with
  | nil => intro initial prior _; exact prior
  | cons entry rest ih =>
    intro initial prior ready
    have first := ready 0 entry (by simp)
    apply ih (historyModelStep values initial entry) (prior.package first)
    intro i later atLater
    have laterReady := ready (i + 1) later (by simpa using atLater)
    simpa only [List.take_succ_cons, List.foldl_cons] using laterReady

/-- The model fold retains every installed declaration, in package order. -/
theorem historyModel_constants (values : Spec.HistoryEntry → Name → (Name → Nat) → V)
    (history : Spec.DeclHistory) :
    (historyModel values history).image.consts = history.installed.map Spec.InstalledDecl.image := by
  suffices general : ∀ initial : HistoryModelState V,
      (history.foldl (historyModelStep values) initial).image.consts =
        initial.image.consts ++ history.installed.map Spec.InstalledDecl.image by
    simpa [historyModel, HistoryModelState.empty, Env.empty] using general .empty
  induction history with
  | nil => intro initial; simp [Spec.DeclHistory.installed]
  | cons entry rest ih =>
    intro initial
    simp only [List.foldl_cons, ih, historyModelStep, Spec.DeclHistory.installed,
      List.flatMap_cons, List.map_append, packageConstants, List.append_assoc]

/-- Complete stored readings supply the source-to-installed syntax and name
association, independently of which set valuation is chosen. -/
theorem history_source_association {history finalState}
    (installed : Spec.HistoryInstalled history finalState) :
    ∀ d ∈ history.installed, d.image.name = d.declaration.name ∧
      Spec.SyntaxAgrees d.declaration.type d.image.toConstantVal.type := by
  intro d member
  obtain ⟨_, _, _, _, association⟩ := installed.reading d member
  exact ⟨association.2.2.1, association.2.2.2.2.1⟩

/-- Resolution in the constructed prefix and recorded installed syntax give
clean type support. A separate semantic or input-path assumption about the
cleanliness of each type is unnecessary. -/
theorem history_clean_types {history finalState}
    (installed : Spec.HistoryInstalled history finalState)
    (values : Spec.HistoryEntry → Name → (Name → Nat) → V)
    (built : CleanPrefix (historyModel values history).image (Spec.Clean history)
      (historyModel values history).cval) :
    ∀ ci ∈ (historyModel values history).image.consts, Spec.Clean history ci.name →
      ExprSupported (Spec.Clean history) ci.toConstantVal.type := by
  intro ci member hc n use
  have constants := historyModel_constants values history
  obtain ⟨d, memberD, rfl⟩ := List.mem_map.mp (constants ▸ member)
  have association := history_source_association installed d memberD
  have path : Spec.DependsOn history d.image.name n :=
    installed_dependency memberD association.1.symm
      (.inl ((syntaxAgrees_uses association.2 n).mpr use))
  have resolved := built.typeSupport d.image member hc n use
  cases found : (historyModel values history).image.find? n with
  | none => simp [found] at resolved
  | some other =>
    obtain ⟨d', memberD', same⟩ := List.mem_map.mp (constants ▸ Env.find?_mem found)
    have named : d'.declaration.name = n :=
      (history_source_association installed d' memberD').1.symm.trans
        (congrArg ConstantInfo.name same |>.trans (Env.find?_name found))
    exact hc.dependency ⟨d', memberD', named⟩ path

/-- The meanings of clean reserved constants chosen by the construction.
Excluded reserved constants are handled by valuation completion. -/
structure CleanReservedValues (image : Env) (clean : Name → Prop)
    (seed : Name → (Name → Nat) → V) : Prop where
  falseValue : clean falseName → ∀ φ, seed falseName φ = empty
  equalityValue : clean eqName → ∀ ci p, image.find? eqName = some ci →
    ci.toConstantVal.levelParams = [p] → ∀ φ, seed eqName φ = ModelConstruction.equalityValue (φ p)

/-- Complete the constructed prefix at excluded names. Clean memberships
survive because their types use only clean constants; public reserved-name
laws impose no membership requirement on excluded declarations. -/
theorem complete_prefix_model {image clean} {seed : Name → (Name → Nat) → V}
    (built : CleanPrefix image clean seed)
    (types : ∀ ci ∈ image.consts, clean ci.name → ExprSupported clean ci.toConstantVal.type)
    (reserved : CleanReservedValues image clean seed) :
    Native.RelevantValuation image clean (completeValuation image clean seed) := by
  let agreement : InterpretationAgreement image image clean seed (completeValuation image clean seed) :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ hc φ => (completeValuation_clean hc φ).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ci member hc φ ρ
    obtain ⟨T, meaning, typed⟩ := built.membership ci member hc φ ρ
    exact ⟨T, agreement.denotes meaning (types ci member hc), by
      rw [completeValuation_clean hc]; exact typed⟩
  · intro φ ρ F reading
    cases reading with
    | const _ _ =>
      by_cases hc : clean falseName
      · rw [completeValuation_clean hc, reserved.falseValue hc]
      · simp [completeValuation, hc]
  · intro u φ ρ E A a b reading hA ha hb
    cases reading with
    | @const _ _ _ ci found arity =>
      cases hp : ci.toConstantVal.levelParams with
      | nil => simp [hp] at arity
      | cons p ps =>
        have tail : ps = [] := by simpa [hp] using arity.symm
        subst ps
        by_cases hc : clean eqName
        · rw [completeValuation_clean hc, reserved.equalityValue hc ci p found hp]
          simpa [Level.substFn] using (equalityValue_apply hA ha hb)
        · have separate : eqName ≠ falseName := by decide
          simpa [completeValuation, hc, separate, found, hp, Level.substFn] using
            (equalityValue_apply hA ha hb)

private theorem find_eq_of_members {α : Type*} {xs ys : List α} {p : α → Bool}
    (members : ∀ x, x ∈ xs ↔ x ∈ ys)
    (unique : ∀ x ∈ xs, ∀ y ∈ xs, p x = true → p y = true → x = y) :
    xs.find? p = ys.find? p := by
  cases hx : xs.find? p with
  | none =>
    cases hy : ys.find? p with
    | none => rfl
    | some y =>
      exact False.elim ((List.find?_eq_none.mp hx y
        ((members y).mpr (List.mem_of_find?_eq_some hy))) (List.find?_some hy))
  | some x =>
    cases hy : ys.find? p with
    | none =>
      exact False.elim ((List.find?_eq_none.mp hy x
        ((members x).mp (List.mem_of_find?_eq_some hx))) (List.find?_some hx))
    | some y =>
      exact congrArg some (unique x (List.mem_of_find?_eq_some hx) y
        ((members y).mpr (List.mem_of_find?_eq_some hy)) (List.find?_some hx) (List.find?_some hy))

omit [SetTheory V] in
/-- Canonical denotation images with the same declarations have identical
constant and projection lookups, independent of arena enumeration order. -/
theorem canonical_image_agreement {source target : Env}
    (members : ∀ ci, ci ∈ source.consts ↔ ci ∈ target.consts)
    (unique : ∀ a ∈ source.consts, ∀ b ∈ source.consts, a.name = b.name → a = b)
    (sourceTables : source.tables = Spec.projectionTables source.consts)
    (targetTables : target.tables = Spec.projectionTables target.consts)
    (cval : Name → (Name → Nat) → V) :
    InterpretationAgreement source target (fun _ => True) cval cval := by
  have constants : ∀ n, source.find? n = target.find? n := by
    intro n
    apply find_eq_of_members members
    intro a ha b hb pa pb
    exact unique a ha b hb ((by simpa using pa : a.name = n).trans (by simpa using pb : b.name = n).symm)
  have tables : ∀ table, table ∈ source.tables ↔ table ∈ target.tables := by
    intro table
    rw [sourceTables, targetTables]
    constructor
    · intro member
      obtain ⟨ci, present, tableRead⟩ := List.mem_filterMap.mp member
      exact List.mem_filterMap.mpr ⟨ci, (members ci).mp present,
        Spec.projectionTable_stable (fun n c found => (constants n).symm.trans found) tableRead⟩
    · intro member
      obtain ⟨ci, present, tableRead⟩ := List.mem_filterMap.mp member
      exact List.mem_filterMap.mpr ⟨ci, (members ci).mpr present,
        Spec.projectionTable_stable (fun n c found => (constants n).trans found) tableRead⟩
  have tableLookups : ∀ n, source.tables.find? (fun t => t.structName == n) =
      target.tables.find? (fun t => t.structName == n) := by
    intro n
    apply find_eq_of_members tables
    intro a ha b hb pa pb
    rw [sourceTables] at ha hb
    obtain ⟨ca, hca, ra⟩ := List.mem_filterMap.mp ha
    obtain ⟨cb, hcb, rb⟩ := List.mem_filterMap.mp hb
    have names : ca.name = cb.name := by
      rw [← Spec.projectionTable_name ra, ← Spec.projectionTable_name rb]
      exact (by simpa using pa : a.structName = n).trans (by simpa using pb : b.structName = n).symm
    obtain rfl := unique ca hca cb hcb names
    exact Option.some.inj (ra.symm.trans rb)
  refine ⟨fun n _ => constants n, ?_, fun _ _ _ => rfl⟩
  intro n _ i
  simp only [Env.findProj?, Env.findTable?, constants n, tableLookups n]

/-- The construction's declaration list and the actual final arena image
contain exactly the same installed records. -/
theorem history_image_members {history finalState image}
    (installed : Spec.HistoryInstalled history finalState)
    (reading : Spec.EnvironmentReads finalState.t finalState.env image)
    (values : Spec.HistoryEntry → Name → (Name → Nat) → V) (ci : ConstantInfo) :
    ci ∈ (historyModel values history).image.consts ↔ ci ∈ image.consts := by
  rw [historyModel_constants]
  constructor
  · intro member
    obtain ⟨d, memberD, rfl⟩ := List.mem_map.mp member
    obtain ⟨id, raw, found, _, association⟩ := installed.reading d memberD
    exact (reading.mem_iff d.image).mpr ⟨id, raw, found, association.1⟩
  · intro member
    obtain ⟨id, raw, found, read⟩ := (reading.mem_iff ci).mp member
    obtain ⟨d, member, association⟩ := installed.coverage id raw found
    exact List.mem_map.mpr ⟨d, member, association.1.functional read⟩

/-- The history construction and actual final reading agree at every lookup,
including structure-field positions. Their enumeration orders may differ. -/
theorem history_image_agreement {history finalState image}
    (installed : Spec.HistoryInstalled history finalState)
    (reading : Spec.EnvironmentReads finalState.t finalState.env image)
    (coherent : Spec.LookupCoherent finalState.t finalState.env image)
    (values : Spec.HistoryEntry → Name → (Name → Nat) → V)
    (cval : Name → (Name → Nat) → V) :
    InterpretationAgreement (historyModel values history).image image (fun _ => True) cval cval := by
  have members := history_image_members installed reading values
  apply canonical_image_agreement members
    (fun a ha b hb => coherent.unique a ((members a).mp ha) b ((members b).mp hb))
    _ (by cases reading; rfl)
  have general : ∀ (entries : Spec.DeclHistory) (initial : HistoryModelState V), entries ≠ [] →
      (entries.foldl (historyModelStep values) initial).image.tables =
        Spec.projectionTables (entries.foldl (historyModelStep values) initial).image.consts := by
    intro entries
    induction entries with
    | nil => simp
    | cons entry rest ih =>
      intro initial _
      cases rest with
      | nil => rfl
      | cons next rest => exact ih _ (by simp)
  cases history with
  | nil => rfl
  | cons entry rest => exact general _ _ (by simp)

/-- Exact lookup agreement transports the public model to the actual image. -/
theorem relevantValuation_image {source target : Env} {clean : Name → Prop}
    {cval : Name → (Name → Nat) → V}
    (members : ∀ ci, ci ∈ source.consts ↔ ci ∈ target.consts)
    (agreement : InterpretationAgreement source target (fun _ => True) cval cval)
    (model : Native.RelevantValuation source clean cval) :
    Native.RelevantValuation target clean cval := by
  refine ⟨?_, ?_, ?_⟩
  · intro ci member hc φ ρ
    obtain ⟨T, meaning, typed⟩ := model.1 ci ((members ci).mpr member) hc φ ρ
    exact ⟨T, agreement.denotes meaning (fun _ _ => trivial), typed⟩
  · intro φ ρ F meaning
    exact model.2.1 φ ρ F (agreement.symm.denotes meaning (fun _ _ => trivial))
  · intro u φ ρ E A a b meaning hA ha hb
    exact model.2.2 u φ ρ E A a b
      (agreement.symm.denotes meaning (fun _ _ => trivial)) hA ha hb

/-- A model of the installed declaration sequence from prefix-local package
semantics, dependency cleanliness and the chosen reserved interpretations.
This theorem assumes no final `SemWorld` or final relevant model. -/
theorem history_relevantModel (history : Spec.DeclHistory) {finalState}
    (installed : Spec.HistoryInstalled history finalState)
    (values : Spec.HistoryEntry → Name → (Name → Nat) → V)
    (ready : ∀ i entry, history[i]? = some entry →
      PackageStepReady (Spec.Clean history) values (historyModel values (history.take i)) entry)
    (reserved : CleanReservedValues (historyModel values history).image (Spec.Clean history)
      (historyModel values history).cval) :
    Spec.RelevantModel V (historyModel values history).image (Spec.Clean history) := by
  have built := construct_history_prefix history _ values ready
  exact ⟨_, complete_prefix_model built (history_clean_types installed values built) reserved⟩

/-- The constructed model is a model of the actual final arena reading,
not merely an environment with the same declaration list in history order. -/
theorem installed_history_relevantModel {history finalState image}
    (installed : Spec.HistoryInstalled history finalState)
    (reading : Spec.EnvironmentReads finalState.t finalState.env image)
    (coherent : Spec.LookupCoherent finalState.t finalState.env image)
    (values : Spec.HistoryEntry → Name → (Name → Nat) → V)
    (ready : ∀ i entry, history[i]? = some entry →
      PackageStepReady (Spec.Clean history) values (historyModel values (history.take i)) entry)
    (reserved : CleanReservedValues (historyModel values history).image (Spec.Clean history)
      (historyModel values history).cval) :
    Spec.RelevantModel V image (Spec.Clean history) := by
  obtain ⟨cval, model⟩ := history_relevantModel history installed values ready reserved
  exact ⟨cval, relevantValuation_image (history_image_members installed reading values)
    (history_image_agreement installed reading coherent values cval) model⟩

/-- Prefix-local semantic inputs for an accepted installed history. The
package field is discharged jointly by MC's chosen leaves, SEM3's scoped
checking soundness and MCB's block construction. The reserved field belongs
to MC's basis construction. Neither assumes a final semantic world. -/
structure HistoryModelInputs (history : Spec.DeclHistory) where
  values : Spec.HistoryEntry → Name → (Name → Nat) → V
  packages : ∀ i entry, history[i]? = some entry →
    PackageStepReady (Spec.Clean history) values (historyModel values (history.take i)) entry
  reserved : CleanReservedValues (historyModel values history).image (Spec.Clean history)
    (historyModel values history).cval

/-- Accepted-history model assembly with all semantic inputs local to the
modeled declaration prefixes. The syntax image is chosen independently of
the set theory; complete installation supplies its reading and coherence. -/
theorem accepted_history_model {history finalState}
    (accepted : Spec.AcceptedHistory history finalState)
    (inputs : HistoryModelInputs (V := V) history) :
    ∃ image, Spec.EnvironmentReads finalState.t finalState.env image ∧
      Spec.RelevantModel V image (Spec.Clean history) := by
  obtain ⟨image, invariant⟩ := accepted.1.representation
  exact ⟨image, invariant.reading, installed_history_relevantModel accepted.1
    invariant.reading invariant.lookup inputs.values inputs.packages inputs.reserved⟩

/-- Prefix-local construction supplies clean relevant models in every set
theory. The environment image is selected before the set theory, from the
actual installation's representation invariant. Native construction fields
are additional obligations of the public semantic core. -/
theorem relevantModels_of_historyModelInputs
    (inputs : ∀ history finalState, Spec.AcceptedHistory.{u} history finalState →
      ∀ (X : Type v) [SetTheory X], Nonempty (HistoryModelInputs (V := X) history)) :
    ∀ history finalState, Spec.AcceptedHistory.{u} history finalState →
      ∃ image, Spec.EnvironmentReads finalState.t finalState.env image ∧
        ∀ (X : Type v) [SetTheory X], Spec.RelevantModel X image (Spec.Clean history) := by
  intro history finalState accepted
  obtain ⟨image, invariant⟩ := accepted.1.representation
  refine ⟨image, invariant.reading, ?_⟩
  intro X theory
  obtain ⟨localInputs⟩ := inputs history finalState accepted X
  exact installed_history_relevantModel accepted.1 invariant.reading invariant.lookup
    localInputs.values localInputs.packages localInputs.reserved

end Kernel.Proof.ModelConstruction
