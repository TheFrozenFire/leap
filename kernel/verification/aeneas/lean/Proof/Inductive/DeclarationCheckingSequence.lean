import Proof.Inductive.ConstructorRestart
import Proof.Inductive.TypedDeclarationChecking
import Proof.Inductive.DeclarationHistory

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- A declaration, its original optional body, and its proposition-checking flag, expressed by kernel arena handles. -/
structure DeclarationCheckingJob where
  declaration : env.Decl
  value : Option U32
  theorem_ : Bool

/-- Structural universe parameters and closed readings of the declaration's type and original optional body. -/
def DeclarationCheckingJob.Reads (job : DeclarationCheckingJob) (terms : term.Terms)
    (environment : env.Environment) : Prop :=
  ∃ parameters, List.Forall₂ (CNameReads environment) job.declaration.params.val parameters ∧
    (∃ expression, ExprReads terms environment noLocals job.declaration.ty expression) ∧
    ∀ body, job.value = some body → ∃ expression, ExprReads terms environment noLocals body expression

/-- The type and original body certificates, including the body's exact declared-type agreement. -/
def DeclarationCheckingJob.Checked (job : DeclarationCheckingJob) (world : World) : Prop :=
  ∃ parameters, List.Forall₂ (CNameReads world.environment) job.declaration.params.val parameters ∧
    TypedDeclarationCertificates world parameters job.declaration job.value

theorem DeclarationCheckingJob.Reads.mono {job : DeclarationCheckingJob} {terms terms' environment environment'}
    (reading : job.Reads terms environment) (growth : ReadingExtends terms terms' environment environment') :
    job.Reads terms' environment' := by
  obtain ⟨parameters, universes, ⟨type, typeRead⟩, bodies⟩ := reading
  refine ⟨parameters, universes.imp (fun _ _ read => read.mono growth), ⟨type, typeRead.mono growth⟩, ?_⟩
  intro body present
  obtain ⟨expression, read⟩ := bodies body present
  exact ⟨expression, read.mono growth⟩

theorem DeclarationCheckingJob.Checked.mono {job : DeclarationCheckingJob} {world world'}
    (checked : job.Checked world)
    (growth : ReadingExtends world.terms world'.terms world.environment world'.environment)
    (extension : WorldExtends world world') : job.Checked world' := by
  obtain ⟨parameters, universes, ⟨typeCertificate⟩, bodies⟩ := checked
  refine ⟨parameters, universes.imp (fun _ _ read => read.mono growth),
    ⟨typeCertificate.mono growth⟩, ?_⟩
  intro body present
  obtain ⟨certificate⟩ := bodies body present
  exact ⟨certificate.mono growth extension⟩

/-- Ordinary declarations are checked by the typed-declaration entry point; inductive declarations retain their package checks. -/
def OrdinaryDeclaration (declaration : env.Decl) : Prop :=
  match declaration.kind with
  | .Axiom | .Opaque | .Definition _ _ => True
  | _ => False

/-- Checked ordinary jobs supply the installed declaration's certificates directly. Generated inductive declarations use their package certificates. -/
theorem DeclarationCheckingJob.installedCertificates {job : DeclarationCheckingJob} {world names engine}
    (checked : job.Checked world)
    (matching : StructuralWorldMatches world names engine)
    (installed : lookupDecl engine.env job.declaration.name = ok (some job.declaration))
    (ordinary : OrdinaryDeclaration job.declaration)
    (body : ∀ value hints, job.declaration.kind = .Definition value hints → job.value = some value) :
    InstalledDeclarationCertificates world job.declaration := by
  obtain ⟨parameters, universes, typeCertificate, bodies⟩ := checked
  obtain ⟨declaration, found, reading⟩ := matching.declaration_of_lookup
    (by simpa only [matching.environment] using installed)
  have unique : ∀ actual, world.decl job.declaration.name = some actual → actual = declaration := by
    intro actual present
    exact Option.some.inj (present.symm.trans found)
  have parameterEq : declaration.params = parameters :=
    forall₂_functional (r := CNameReads world.environment) CNameReads.functional reading.params universes
  constructor
  · intro actual present
    cases unique actual present
    simpa only [parameterEq, reading.ty] using typeCertificate
  · intro actual value hints present kind
    cases unique actual present
    have rawKind := reading.kind.symm.trans kind
    simpa only [parameterEq, reading.ty] using bodies value (body value hints rawKind)
  · intro actual np ni nm minors rules k parent rule present kind member
    cases unique actual present
    have rawKind := reading.kind.symm.trans kind
    unfold OrdinaryDeclaration at ordinary
    rw [rawKind] at ordinary
    cases ordinary
  · intro actual parent params fields present kind
    cases unique actual present
    have rawKind := reading.kind.symm.trans kind
    unfold OrdinaryDeclaration at ordinary
    rw [rawKind] at ordinary
    cases ordinary
  · intro actual parent params fields present kind
    cases unique actual present
    have rawKind := reading.kind.symm.trans kind
    unfold OrdinaryDeclaration at ordinary
    rw [rawKind] at ordinary
    cases ordinary

/-- The syntax and declaration world retained across checking jobs with possibly different universe parameters and scopes. -/
structure CheckingJobExtension {names before after}
    (source : ConstructorState names before) (target : ConstructorState names after) : Prop where
  environment : after.en.env = before.en.env
  nodes : arenaData before.en.t.scope.nodes <+: arenaData after.en.t.scope.nodes
  levels : arenaData before.en.t.u.levels <+: arenaData after.en.t.u.levels
  world : TermsWorldExtends source.world target.world before.en.t after.en.t before.en.env

theorem CheckingJobExtension.reading {names before after source target}
    (extension : @CheckingJobExtension names before after source target) :
    ReadingExtends before.en.t after.en.t before.en.env after.en.env :=
  ⟨arenaExtends_of_prefix extension.nodes, arenaExtends_of_prefix extension.levels,
    by rw [extension.environment]; exact .refl _⟩

theorem CheckingJobExtension.worldReading {names before after source target}
    (extension : @CheckingJobExtension names before after source target) :
    ReadingExtends source.world.terms target.world.terms source.world.environment target.world.environment := by
  rw [← source.invariant.world.storage, ← target.invariant.world.storage,
    ← source.invariant.world.environment, ← target.invariant.world.environment]
  exact extension.reading

theorem CheckingJobExtension.trans {names before middle after source current target}
    (first : @CheckingJobExtension names before middle source current)
    (second : @CheckingJobExtension names middle after current target) : CheckingJobExtension source target := by
  have world : TermsWorldExtends current.world target.world middle.en.t after.en.t before.en.env := by
    simpa only [first.environment] using second.world
  exact ⟨second.environment.trans first.environment, first.nodes.trans second.nodes,
    first.levels.trans second.levels, first.world.trans world first.nodes first.levels
      ⟨arenaExtends_of_prefix second.nodes, arenaExtends_of_prefix second.levels, .refl _⟩⟩

/-- Consecutive declaration jobs reuse the preceding store, create a fresh checker with the declaration's parameters, and execute the generated typed-declaration checker. -/
inductive DeclarationCheckingSequence : check.Checker → List DeclarationCheckingJob → check.Checker → Prop
  | nil {checker} : DeclarationCheckingSequence checker [] checker
  | cons {before fresh middle after job rest} :
      check.Checker.new before.en.t before.en.env before.en.s job.declaration.params = ok fresh →
      check.check_typed fresh.en job.declaration job.value job.theorem_ = ok (.Ok (), middle.en) →
      DeclarationCheckingSequence middle rest after → DeclarationCheckingSequence before (job :: rest) after

/-- A successful generated declaration job returns its certificates and the invariant and bounds needed by the next checker, all on one output ghost. -/
theorem declarationCheckingJob {names before fresh after} {job : DeclarationCheckingJob}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (state : ConstructorState names before)
    (bounds : CheckerPhaseBounds state.ghost before.en.s)
    (known : nbe.Known.new before.en.env = ok state.world.known)
    (reading : job.Reads before.en.t before.en.env)
    (created : check.Checker.new before.en.t before.en.env before.en.s job.declaration.params = ok fresh)
    (accepted : check.check_typed fresh.en job.declaration job.value job.theorem_ = ok (.Ok (), after.en)) :
    ∃ target : ConstructorState names after, CheckingJobExtension state target ∧
      CheckerPhaseBounds target.ghost after.en.s ∧ job.Checked target.world := by
  obtain ⟨parameters, universes, ⟨type, typeRead⟩, bodies⟩ := reading
  obtain ⟨initial, worldEq, contextEq, ghostEq, frameEq, initialBounds⟩ :=
    constructorState_fresh state bounds.contexts bounds.catalog bounds.scopes known universes created
  obtain ⟨termsEq, envEq, _⟩ := checker_new_shape created
  obtain ⟨target, extension, finalBounds, certificates⟩ := check_typed_state core initial initialBounds
    (by simpa only [termsEq, envEq] using typeRead)
    (by simpa only [termsEq, envEq] using bodies) (by rw [frameEq]) accepted
  have growth : ReadingExtends before.en.t after.en.t before.en.env after.en.env := by
    simpa only [termsEq, envEq] using extension.reading
  have wx : TermsWorldExtends state.world target.world before.en.t after.en.t before.en.env := by
    simpa only [worldEq, termsEq, envEq] using extension.world
  refine ⟨target, ⟨extension.environment.trans envEq, by simpa only [termsEq] using extension.nodes,
    by simpa only [termsEq] using extension.levels, wx⟩, finalBounds,
    parameters, ?_, certificates⟩
  exact universes.imp (fun _ _ read => by
    simpa only [target.invariant.world.environment] using read.mono growth)

/-- Every successive declaration job preserves the complete evaluator invariant and all reused-store issuance bounds. Earlier type and body certificates survive in input order at the final world. -/
theorem DeclarationCheckingSequence.refines {names before after jobs}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (run : DeclarationCheckingSequence before jobs after)
    (state : ConstructorState names before)
    (bounds : CheckerPhaseBounds state.ghost before.en.s)
    (known : nbe.Known.new before.en.env = ok state.world.known)
    (readings : ∀ job ∈ jobs, job.Reads before.en.t before.en.env) :
    ∃ target : ConstructorState names after, CheckingJobExtension state target ∧
      CheckerPhaseBounds target.ghost after.en.s ∧
      List.Forall (fun job => job.Checked target.world) jobs := by
  induction run with
  | nil =>
    exact ⟨state, ⟨rfl, List.prefix_refl _, List.prefix_refl _, .refl _ _ _⟩, bounds, trivial⟩
  | @cons before fresh middle after job rest created checks tail ih =>
    obtain ⟨current, first, currentBounds, checked⟩ := declarationCheckingJob core state bounds known
      (readings job (by simp)) created checks
    have known' : nbe.Known.new middle.en.env = ok current.world.known := by
      rw [first.environment, first.world.known]
      exact known
    obtain ⟨target, second, finalBounds, checkedRest⟩ := ih current currentBounds known'
      (fun later member => (readings later (by simp [member])).mono first.reading)
    exact ⟨target, first.trans second, finalBounds,
      by rw [List.forall_cons]; exact ⟨checked.mono second.worldReading second.world.toWorldExtends, checkedRest⟩⟩

/-- Checking at a fixed declaration environment preserves exact installed coverage and all installed declaration certificates. -/
theorem CheckingJobExtension.worldMatches {names before after source target}
    (extension : @CheckingJobExtension names before after source target)
    (matching : WorldMatches source.world names before.en) : WorldMatches target.world names after.en := by
  have effect : DeclarationAdditions before.en.env after.en.env [] := by
    refine ⟨?_, ?_, ?_, ?_, by simp, ?_⟩
    · intro handle raw present
      simpa only [extension.environment] using present
    · simp
    · intro handle raw present
      exact .inl (by simpa only [extension.environment] using present)
    · simp
    · intro n; simp only [List.find?_nil, extension.environment]
  have worldEffect : DeclarationAdditions source.world.environment target.world.environment [] := by
    simpa only [source.invariant.world.environment, target.invariant.world.environment] using effect
  exact worldEffect.worldMatches matching target.invariant extension.worldReading extension.world.toWorldExtends
    (by simp)

/-- Ordered generated declaration jobs preserve the complete installed history and checked world, with the full evaluator invariant and every bound required by the next job. No serialization or reader premise occurs. -/
theorem DeclarationCheckingSequence.checkedHistory {names before after jobs history}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (run : DeclarationCheckingSequence before jobs after)
    (state : ConstructorState names before)
    (bounds : CheckerPhaseBounds state.ghost before.en.s)
    (known : nbe.Known.new before.en.env = ok state.world.known)
    (readings : ∀ job ∈ jobs, job.Reads before.en.t before.en.env)
    (matching : WorldMatches state.world names before.en)
    (historyReads : ArenaHistorySnapshot history before.en.t before.en.env) :
    ∃ target : ConstructorState names after, CheckingJobExtension state target ∧
      CheckerPhaseBounds target.ghost after.en.s ∧
      List.Forall (fun job => job.Checked target.world) jobs ∧
      ArenaHistorySnapshot history after.en.t after.en.env ∧ WorldMatches target.world names after.en := by
  obtain ⟨target, extension, bounds, roots⟩ := run.refines core state bounds known readings
  exact ⟨target, extension, bounds, roots,
    historyReads.mono extension.reading (by intro handle; rw [extension.environment]),
    extension.worldMatches matching⟩

/-- Installation followed by successful declaration checking yields a complete checked history. The installer supplies its initial invariant/world extension and the bridge from checked jobs and generated-package evidence to per-installed-declaration certificates. No declaration is assumed checked at insertion time. -/
theorem ArenaInstallations.checkedAfterJobs {names sourceNames before installed after batches jobs history source}
    (core : ∀ world, Needs.EvaluatorCore world names)
    (installations : ArenaInstallations before batches installed.en)
    (checks : DeclarationCheckingSequence installed jobs after)
    (state : ConstructorState names installed)
    (bounds : CheckerPhaseBounds state.ghost installed.en.s)
    (known : nbe.Known.new installed.en.env = ok state.world.known)
    (readings : ∀ job ∈ jobs, job.Reads installed.en.t installed.en.env)
    (initialMatching : WorldMatches source sourceNames before)
    (initialHistory : ArenaHistorySnapshot history before.t before.env)
    (worldExtension : WorldExtends source state.world)
    (certifyInstalled : ∀ target : ConstructorState names after, CheckingJobExtension state target →
      List.Forall (fun job => job.Checked target.world) jobs →
      ∀ raw ∈ batches.declarations, InstalledDeclarationCertificates target.world raw) :
    ∃ target : ConstructorState names after, CheckingJobExtension state target ∧
      CheckerPhaseBounds target.ghost after.en.s ∧
      List.Forall (fun job => job.Checked target.world) jobs ∧
      ArenaHistorySnapshot (history ++ batches) after.en.t after.en.env ∧
      WorldMatches target.world names after.en := by
  obtain ⟨target, extension, finalBounds, checked⟩ := checks.refines core state bounds known readings
  have effect : DeclarationAdditions source.environment target.world.environment batches.declarations := by
    rw [← initialMatching.environment, ← target.invariant.world.environment, extension.environment]
    exact installations.effect
  have growth : ReadingExtends source.terms target.world.terms source.environment target.world.environment := by
    rw [← initialMatching.storage, ← target.invariant.world.storage,
      ← initialMatching.environment, ← target.invariant.world.environment]
    exact ⟨fun _ _ present => extension.reading.nodes _ _ (installations.growth.nodes _ _ present),
      fun _ _ present => extension.reading.levels _ _ (installations.growth.levels _ _ present),
      fun _ _ present => extension.reading.names _ _ (installations.growth.names _ _ present)⟩
  have world : WorldExtends source target.world :=
    ⟨fun _ _ present => extension.world.node _ _ (worldExtension.node _ _ present),
      fun _ _ present => extension.world.level _ _ (worldExtension.level _ _ present),
      fun _ _ present => extension.world.decl _ _ (worldExtension.decl _ _ present),
      extension.world.known.trans worldExtension.known, fun n h => (extension.world.natOp n (worldExtension.classIs h)).trans (worldExtension.natOp n h),
      fun _ authorized => extension.world.authorized _ (worldExtension.authorized _ authorized)⟩
  exact ⟨target, extension, finalBounds, checked,
    (installations.historySnapshot initialHistory).mono extension.reading
      (by intro handle; rw [extension.environment]),
    effect.worldMatches initialMatching target.invariant growth world (certifyInstalled target extension checked)⟩

end Kernel.Proof.Inductive
