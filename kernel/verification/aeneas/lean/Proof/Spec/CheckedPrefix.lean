import Proof.Spec.CleanModel
import Proof.Nbe.CheckedDeclarations

open Aeneas Aeneas.Std
open ConLeche ConLeche.SetTheory ConLeche.SetModel

namespace Kernel.Proof.ModelConstruction

universe v
variable {V : Type v} [SetTheory V]

/-- Every name installed by a history prefix resolves in its modeled image. -/
def PrefixNames (history : Spec.DeclHistory) (image : Env) : Prop :=
  ∀ n, Spec.Installed history n → (image.find? n).isSome

/-- A complete reading of the checker's history snapshot supplies every
installed prefix name in the modeled image. -/
theorem prefixNames_of_snapshot {history terms environment image}
    (snapshot : Spec.HistorySnapshot history terms environment)
    (reading : Spec.EnvironmentReads terms environment image)
    (coherent : Spec.LookupCoherent terms environment image) : PrefixNames history image := by
  rintro n ⟨installed, member, named⟩
  obtain ⟨id, declaration, lookup, key, association⟩ := snapshot.1 installed member
  have nameRead : Spec.CNameReads environment id n := by
    simpa only [key, named] using association.2.1
  have found := (reading.lookup_iff coherent nameRead).mpr ⟨declaration, lookup, association.1⟩
  simp [found]

/-- A constant input's type and original body depend on declarations already
installed before its insertion, even when its queued check runs later. -/
theorem ordinary_prefix_dependencies {history finalState idx entry declaration}
    (installed : Spec.HistoryInstalled history finalState)
    (atEntry : history[idx]? = some entry) (input : entry.source.event = .constant declaration)
    (safe : declaration.Safe)
    {n} (use : Spec.ExprUses declaration.type n ∨
      (∃ body, declaration.value = some body ∧ Spec.ExprUses body n) ∨
      Spec.SourceKindUses declaration.kind n) :
    Spec.Installed (history.take idx) n ∧ Spec.DependsOn history declaration.name n := by
  have member : declaration ∈ entry.source.event.declarations := by
    simp [input, Spec.SourceEvent.declarations]
  have prior := installed.dependencyOrder idx entry atEntry declaration member n use
  have earlier : Spec.Installed (history.take idx) n := by
    rcases prior with prior | ⟨types, ctors, recs, package, _⟩ | ⟨flagged, _⟩
    · exact prior
    · rw [input] at package
      cases package
    · exact (safe.not_flagged flagged).elim
  refine ⟨earlier, original_dependency ?_ rfl ?_⟩
  · exact List.mem_flatMap.mpr ⟨entry, List.mem_of_getElem? atEntry, member⟩
  · rcases use with ty | body | kind
    · exact .inl ty
    · exact .inr (.inl body)
    · exact .inr (.inr (.inr kind))

/-- Ordinary input types resolve in the insertion prefix, independently of
the later scheduling boundary at which their checks execute. -/
theorem ordinary_type_prefix_support {history finalState idx entry declaration image}
    (installed : Spec.HistoryInstalled history finalState)
    (atEntry : history[idx]? = some entry) (input : entry.source.event = .constant declaration)
    (safe : declaration.Safe)
    (names : PrefixNames (history.take idx) image) :
    ExprSupported (fun n => (image.find? n).isSome) declaration.type :=
  fun n hn => names n (ordinary_prefix_dependencies installed atEntry input safe (.inl hn)).1

/-- Original ordinary bodies resolve in the insertion prefix as well. -/
theorem ordinary_body_prefix_support {history finalState idx entry declaration image body}
    (installed : Spec.HistoryInstalled history finalState)
    (atEntry : history[idx]? = some entry) (input : entry.source.event = .constant declaration)
    (safe : declaration.Safe)
    (value : declaration.value = some body) (names : PrefixNames (history.take idx) image) :
    ExprSupported (fun n => (image.find? n).isSome) body :=
  fun n hn => names n (ordinary_prefix_dependencies installed atEntry input safe (.inr (.inl ⟨body, value, hn⟩))).1

/-- The three derivations of a definition check retain one frame, one pair
of inferred/declared codes, and dependency scope at every recursive rule. -/
def ScopedDefinitionValueCheck (history : Spec.DeclHistory) (root : Name)
    (W : Nbe.World) (R : Nbe.Reading V) (parameters : List Name) (value declaredType : U32) : Prop :=
  ∃ frame inferred declared, frame.params = parameters ∧
    DependencyDerives history root W R frame (.infer .full (.mk id []) value inferred) ∧
    DependencyDerives history root W R frame (.eval (.mk id []) declaredType declared) ∧
    (DependencyDerives history root W R frame (.conv inferred declared) ∨
      DependencyDerives history root W R frame (.conv declared inferred))

omit [SetTheory V] in
/-- Dependency-scoped provenance retains the actual evaluator check. -/
theorem ScopedDefinitionValueCheck.forget {history root W} {R : Nbe.Reading V}
    {parameters value declaredType}
    (check : ScopedDefinitionValueCheck history root W R parameters value declaredType) :
    Nbe.DefinitionValueCheck W parameters value declaredType := by
  obtain ⟨frame, inferred, declared, params, inference, evaluation, conversion⟩ := check
  exact ⟨frame, inferred, declared, params, inference.forget, evaluation.forget,
    conversion.imp ScopedDerives.forget ScopedDerives.forget⟩

omit [SetTheory V] in
/-- A clean definition's entire recorded type comparison is clean, including
both possible orientations of the conversion-cache witness. -/
theorem ScopedDefinitionValueCheck.clean {history root W} {R : Nbe.Reading V}
    {parameters value declaredType} (hc : Spec.Clean history root)
    (check : ScopedDefinitionValueCheck history root W R parameters value declaredType) :
    ∃ frame inferred declared, frame.params = parameters ∧
      CleanDerives history W R frame (.infer .full (.mk id []) value inferred) ∧
      CleanDerives history W R frame (.eval (.mk id []) declaredType declared) ∧
      (CleanDerives history W R frame (.conv inferred declared) ∨
        CleanDerives history W R frame (.conv declared inferred)) := by
  obtain ⟨frame, inferred, declared, params, inference, evaluation, conversion⟩ := check
  exact ⟨frame, inferred, declared, params, checked_derivation_clean hc inference,
    checked_derivation_clean hc evaluation,
    conversion.imp (checked_derivation_clean hc) (checked_derivation_clean hc)⟩

private theorem natCtor_bound (n : Nat) : (natLitToConstructor n).bvarBound = 0 := by
  cases n <;> rfl

private theorem strCtor_bound (s : String) : (strLitToConstructor s).bvarBound = 0 := by
  unfold strLitToConstructor
  simp only [Expr.bvarBound, Nat.zero_max]
  induction s.toList with
  | nil => rfl
  | cons c cs ih => simpa only [List.foldr_cons, Expr.bvarBound, Nat.zero_max] using ih

/-- A denotation depends on the bound valuation only below the expression's
loose-variable bound. Literal expansions have bound zero. -/
theorem denotes_bound_congr {cval : Name → (Name → Nat) → V} {image φ ρ e x}
    (reading : Denotes cval image φ ρ e x) {k : Nat} (bound : e.bvarBound ≤ k)
    {ρ' : Nat → V} (same : ∀ i, i < k → ρ i = ρ' i) : Denotes cval image φ ρ' e x := by
  induction reading generalizing k ρ' with
  | @bvar ρ i =>
    rw [same i (by simp only [Expr.bvarBound] at bound; omega)]
    exact .bvar
  | sort => exact .sort
  | const hf hl => exact .const hf hl
  | app _ _ ihf iha =>
    exact .app (ihf (Nat.le_trans (Nat.le_max_left _ _) bound) same)
      (iha (Nat.le_trans (Nat.le_max_right _ _) bound) same)
  | lam _ _ ihA ihB =>
    refine .lam (ihA (Nat.le_trans (Nat.le_max_left _ _) bound) same) (fun x hx => ?_)
    apply ihB x hx (k := k + 1) (by simp only [Expr.bvarBound] at bound; omega)
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact same i (by omega)
  | pi _ _ ihA ihB =>
    refine .pi (ihA (Nat.le_trans (Nat.le_max_left _ _) bound) same) (fun x hx => ?_)
    apply ihB x hx (k := k + 1) (by simp only [Expr.bvarBound] at bound; omega)
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact same i (by omega)
  | letE _ _ ihv ihb =>
    refine .letE (ihv (by simp only [Expr.bvarBound] at bound; omega) same) ?_
    apply ihb (k := k + 1) (by simp only [Expr.bvarBound] at bound; omega)
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact same i (by omega)
  | proj_table ht _ ih => exact .proj_table ht (ih bound same)
  | natLit _ ih => exact .natLit (ih (by rw [natCtor_bound]; omega) same)
  | strLit _ ih => exact .strLit (ih (by rw [strCtor_bound]; omega) same)

/-- Closed expression meanings are independent of the external bound frame. -/
theorem denotes_closed_congr {cval : Name → (Name → Nat) → V} {image φ ρ e x}
    (reading : Denotes cval image φ ρ e x) (closed : e.bvarBound = 0) (ρ' : Nat → V) :
    Denotes cval image φ ρ' e x :=
  denotes_bound_congr reading (k := 0) (by omega) (fun _ hi => by omega)

/-- A definition's value is chosen once per universe assignment from its
closed body in the preceding prefix. -/
noncomputable def definitionValue (image : Env) (before : Name → (Name → Nat) → V)
    (body : Expr) (φ : Name → Nat) : V := by
  classical
  exact if h : ∃ x, Denotes before image φ (fun _ => pt) body x then Classical.choose h else empty

/-- The chosen definition value equals every reading of its closed body. -/
theorem definitionValue_eq {image before body φ ρ x}
    (closed : body.bvarBound = 0) (reading : Denotes (V := V) before image φ ρ body x) :
    definitionValue image before body φ = x := by
  have existsValue : ∃ y, Denotes before image φ (fun _ => pt) body y :=
    ⟨x, denotes_closed_congr reading closed _⟩
  rw [definitionValue, dite_eq_left existsValue]
  exact Denotes_functional (Classical.choose_spec existsValue) (denotes_closed_congr reading closed _)

/-- Semantic checking of a closed ordinary body in its preceding prefix.
The type and body share a valuation and result; no final-world model occurs. -/
def DefinitionPrefixSound (image : Env) (before : Name → (Name → Nat) → V)
    (type body : Expr) : Prop :=
  ∀ φ, ∃ T x, Denotes before image φ (fun _ => pt) type T ∧
    Denotes before image φ (fun _ => pt) body x ∧ x ∈ˢ T

/-- Prefix soundness supplies the semantic premise of an ordinary extension.
Closedness turns a check at the empty bound frame into membership at every
external bound frame without making a new value choice. -/
theorem ordinaryValue_of_definition {image ci body} {before : Name → (Name → Nat) → V}
    (typeSupport : ExprSupported (fun n => (image.find? n).isSome) ci.toConstantVal.type)
    (typeClosed : ci.toConstantVal.type.bvarBound = 0) (bodyClosed : body.bvarBound = 0)
    (sound : DefinitionPrefixSound image before ci.toConstantVal.type body) :
    OrdinaryValue image ci before (definitionValue image before body) where
  typeSupport := typeSupport
  typed φ ρ := by
    obtain ⟨T, x, ht, hb, member⟩ := sound φ
    exact ⟨T, denotes_closed_congr ht typeClosed ρ, by rw [definitionValue_eq bodyClosed hb]; exact member⟩

/-- A fresh ordinary definition is ready for the prefix construction once
its dependency-scoped check has been interpreted in that prefix. -/
theorem ordinaryStepReady_of_definition {image ci body clean} {before : Name → (Name → Nat) → V}
    (fresh : image.find? ci.name = none)
    (typeSupport : ExprSupported (fun n => (image.find? n).isSome) ci.toConstantVal.type)
    (typeClosed : ci.toConstantVal.type.bvarBound = 0) (bodyClosed : body.bvarBound = 0)
    (sound : clean ci.name → DefinitionPrefixSound image before ci.toConstantVal.type body) :
    OrdinaryStepReady clean (image, before) (ci, definitionValue image before body) :=
  ⟨fresh, fun hc => ordinaryValue_of_definition typeSupport typeClosed bodyClosed (sound hc)⟩

end Kernel.Proof.ModelConstruction
