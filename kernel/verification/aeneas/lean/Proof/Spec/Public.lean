module

public import Proof.Spec.Model
public import Proof.Spec.HistorySafety
public import Proof.Native.ModelProperties

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Spec

noncomputable section

universe u w

open ConLeche.SetTheory ConLeche.SetModel

/-- The driver's successful result has precisely the process acceptance status. -/
theorem status_zero_iff (error : Option error_ast.Error) :
    verified_driver.status error = ok 0#i32 ↔ error = none := by
  cases error with
  | none => simp [verified_driver.status]
  | some e => cases e <;> simp [verified_driver.status, error_ast.Error.exit_code]

/-- Parser obligation: every successful call of the actual line consumer returns exactly its first line's length, including the fast paths. This rules out `Shell.Lines.wrong`. -/
def LineConsumerLength : Prop :=
  ∀ {T : Type u} (R : alloc.io.read.Read T) c line rest len c',
    Shell.readStep R c (line, rest) = ok (.Ok len, c') → len.val = (Shell.firstLine rest.val).length

/-- Shell obligation: a successfully submitted and finished batch supplies an actual successful check of every queued job against the prepared checking snapshot. The job includes its original value and theorem flag. -/
def QueuedJobsChecked : Prop :=
  ∀ before joined batch submitted finalState,
    parse.Input.finish before = ok (.Ok (), joined) → Shell.prepare joined = ok batch →
    parse.Input.submit before = ok (.Ok (), submitted) → parse.Input.finish submitted = ok (.Ok (), finalState) →
    ∀ job ∈ batch.jobs.val, ∃ terms store terms' store',
      parse.check_job terms batch.env store job = ok (terms', store', .Ok ())

/-- The accepted-history model-construction hypothesis. Fixed same-version
certificate carriers are chosen before the input history or set model. The
constructed valuation has the actual syntax image, clean membership laws,
and the named native interpretation properties. -/
structure SemanticCore : Prop where
  /-- Model construction supplies constant meanings with parameter locality
  and conservative fixed support. These are properties of the interpretation
  it chooses, rather than operational contracts for arbitrary valuations. A
  reference witness is needed only for a successful load. -/
  construct : ∃ sources : ∀ version, (pins : Native.VersionReading version) →
      Native.VersionCertificateSource pins,
    ∀ history finalState, AcceptedHistory.{u} history finalState →
      ∃ image, EnvironmentReads finalState.t finalState.env image ∧
        ∀ (V : Type w) [ConLeche.SetTheory V], ∃ cval : ConLeche.Name → (ConLeche.Name → Nat) → V,
          Native.RelevantValuation image (Clean history) cval ∧
          Native.ModelConstructionHypothesis sources image cval (Clean history)

/-- The model-construction hypothesis supplies the public clean model of an
accepted history, forgetting its additional interpretation properties. -/
theorem SemanticCore.model (semantics : SemanticCore.{u,w})
    {history finalState} (accepted : AcceptedHistory.{u} history finalState) :
    ∃ image, EnvironmentReads finalState.t finalState.env image ∧
      ∀ (V : Type w) [ConLeche.SetTheory V], RelevantModel V image (Clean history) := by
  obtain ⟨sources, construction⟩ := semantics.construct
  obtain ⟨image, reading, models⟩ := construction history finalState accepted
  refine ⟨image, reading, fun V _ => ?_⟩
  obtain ⟨cval, valuation, _⟩ := models V
  exact ⟨cval, valuation⟩

/-- Byte refinement target: successful generated `new/read` execution yields a complete checked history with every source record, original body and original package preserved in record order. -/
def ByteComposition : Prop :=
  ∀ {T : Type u} (R : alloc.io.read.Read T) input bytes threads size finalState,
    Accepts R input bytes threads size finalState →
    ∃ history, AcceptedHistory.{u} history finalState ∧ SourcePreserved bytes history

/-- The generated acceptance path has an exact source-preserving checked history and a syntax image fixed before quantification over the set model. -/
def MainTheorem : Prop :=
  ∀ {T : Type u} (R : alloc.io.read.Read T) input bytes threads size finalState,
    Accepts R input bytes threads size finalState →
    ∃ history env, AcceptedHistory.{u} history finalState ∧ SourcePreserved bytes history ∧
      EnvironmentReads finalState.t finalState.env env ∧
      ∀ (V : Type w) [ConLeche.SetTheory V], RelevantModel V env (Clean history)

/-- The public semantic theorem is the composition of byte refinement and the semantic core. -/
theorem mainTheorem_of_components (semantics : SemanticCore.{u,w}) (bytes : ByteComposition.{u}) :
    MainTheorem.{u,w} := by
  intro T R input source threads size finalState accepted
  obtain ⟨history, checked, preserved⟩ := bytes R input source threads size finalState accepted
  obtain ⟨env, reading, model⟩ := semantics.model checked
  exact ⟨history, env, checked, preserved, reading, model⟩

/-- The bytes have a complete record interpretation, and every original axiom in every complete interpretation has one of the three approved structural names. -/
def ApprovedAxiomsOnly (bytes : List Std.U8) : Prop :=
  (∃ events, RecordsRead bytes events) ∧ ∀ events, RecordsRead bytes events →
    ∀ located ∈ events, ∀ d ∈ located.event.declarations, d.kind = .axiomK → ApprovedAxiom d.name

/-- The bytes have a complete record interpretation, and every complete interpretation contains an original theorem record whose resolved declared type is exactly `False`. -/
def HasTheoremFalse (bytes : List Std.U8) : Prop :=
  (∃ events, RecordsRead bytes events) ∧ ∀ events, RecordsRead bytes events →
    ∃ located ∈ events, ∃ d ∈ located.event.declarations,
      d.kind = .theoremK ∧ d.type = .const ConLeche.falseName []

/-- The approved-axioms byte predicate covers each installed mathematical axiom, using exact source preservation and the no-generated-axioms clause of installed history coverage. -/
theorem approved_history_axioms {bytes history finalState}
    (approved : ApprovedAxiomsOnly bytes) (preserved : SourcePreserved bytes history)
    (installed : HistoryInstalled history finalState) :
    ∀ d ∈ history.installed, d.declaration.kind = .axiomK → ApprovedAxiom d.declaration.name := by
  intro d hd hk
  obtain ⟨source, hs, hn, hkind⟩ := installed.axioms d hd hk
  obtain ⟨entry, he, hsource⟩ := List.mem_flatMap.mp hs
  rw [← hn]
  exact approved.2 _ preserved.1 entry.source (List.mem_map.mpr ⟨entry, he, rfl⟩) source hsource hkind

/-- Every actual installed `Kind.Axiom` has an approved structural name when the byte predicate and exact source-preserving history hold. -/
theorem approved_installed_axioms {bytes history finalState}
    (approved : ApprovedAxiomsOnly bytes) (preserved : SourcePreserved bytes history)
    (installed : HistoryInstalled history finalState) {id d}
    (lookup : lookupDecl finalState.env id = ok (some d)) (kind : d.kind = .Axiom) :
    ∃ n, CNameReads finalState.env d.name n ∧ ApprovedAxiom n := by
  obtain ⟨decl, hd, hmatch⟩ := installed.coverage id d lookup
  exact ⟨decl.declaration.name, hmatch.2.1,
    approved_history_axioms approved preserved installed decl hd (hmatch.2.2.2.2.2.2.2.1.mp kind)⟩

/-- The byte-only consistency target retains an explicit set-theory hypothesis and excludes every successful final state. -/
def ByteCorollary : Prop :=
  ∀ (V : Type w) [ConLeche.SetTheory V], ∀ {T : Type u} (R : alloc.io.read.Read T) input bytes threads size,
    ApprovedAxiomsOnly bytes → HasTheoremFalse bytes → ¬ ∃ finalState, Accepts R input bytes threads size finalState

/-- Approved byte axioms and executed use guards make every safe installed declaration clean. -/
theorem clean_of_approved_bytes {bytes history finalState}
    (approved : ApprovedAxiomsOnly bytes) (preserved : SourcePreserved bytes history)
    (installed : HistoryInstalled history finalState) {entry}
    (member : entry ∈ history.installed) (safe : entry.declaration.Safe) :
    Clean history entry.declaration.name := by
  have noForbidden : ∀ m, ¬ ForbiddenAxiom history m := by
    rintro m ⟨d, hd, rfl, hk, hbad⟩
    exact hbad (approved_history_axioms approved preserved installed d hd hk)
  apply clean_of_axiom_free ⟨entry, member, rfl⟩
  · exact noForbidden
  · exact fun _ path => installed.safe_dependencies member safe (fun m _ => noForbidden m) path

/-- Exact source and installed coverage preserve a theorem's declared `False` type in every denotation image. -/
theorem false_record_survives_safe {bytes history finalState env}
    (hasFalse : HasTheoremFalse bytes) (preserved : SourcePreserved bytes history)
    (installed : HistoryInstalled history finalState) (reading : EnvironmentReads finalState.t finalState.env env) :
    ∃ d ∈ env.consts,
      (∃ entry ∈ history.installed, entry.declaration.name = d.name ∧ entry.declaration.Safe) ∧
      d.toConstantVal.type = .const ConLeche.falseName [] := by
  obtain ⟨located, hl, source, hs, sourceKind, ht⟩ := hasFalse.2 _ preserved.1
  obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hl
  obtain ⟨decl, hd, _hn, _, hty, _, _, unsafeEq, partialEq⟩ := installed.sources entry he source hs
  have hmem : decl ∈ history.installed := List.mem_flatMap.mpr ⟨entry, he, hd⟩
  obtain ⟨id, raw, hlookup, _, hmatch⟩ := installed.reading decl hmem
  have imageMem := (reading.mem_iff decl.image).mpr ⟨id, raw, hlookup, hmatch.1⟩
  have sourceSafe : source.Safe := by
    exact theorem_record_safe preserved.1 (List.mem_map.mpr ⟨entry, he, rfl⟩) hs sourceKind
  have declarationSafe : decl.declaration.Safe :=
    ⟨unsafeEq.trans sourceSafe.1, partialEq.trans sourceSafe.2⟩
  refine ⟨decl.image, imageMem, ⟨decl, hmem, hmatch.2.2.1.symm, declarationSafe⟩, ?_⟩
  have agree := hmatch.2.2.2.2.1
  rw [hty, ht] at agree
  exact agree.const_nil

/-- Exact source and installed coverage preserve a theorem's declared `False` type in every denotation image. -/
theorem false_record_survives {bytes history finalState env}
    (hasFalse : HasTheoremFalse bytes) (preserved : SourcePreserved bytes history)
    (installed : HistoryInstalled history finalState)
    (reading : EnvironmentReads finalState.t finalState.env env) :
    ∃ d ∈ env.consts, Installed history d.name ∧
      d.toConstantVal.type = .const ConLeche.falseName [] := by
  obtain ⟨d, member, ⟨entry, installedMember, named, _⟩, type⟩ :=
    false_record_survives_safe hasFalse preserved installed reading
  exact ⟨d, member, ⟨entry, installedMember, named⟩, type⟩

/-- The main theorem proves the standalone byte headline without assuming the existence of a set-theory model. The caller supplies that hypothesis. -/
theorem byteCorollary_of_main (main : MainTheorem.{u,w}) : ByteCorollary.{u,w} := by
  intro V theory T R input bytes threads size approved hasFalse accepted
  obtain ⟨finalState, accepted⟩ := accepted
  obtain ⟨history, env, checked, preserved, reading, model⟩ := main R input bytes threads size finalState accepted
  obtain ⟨d, hd, ⟨entry, member, named, safe⟩, ht⟩ :=
    false_record_survives_safe hasFalse preserved checked.1 reading
  have clean : Clean history d.name := named ▸
    clean_of_approved_bytes approved preserved checked.1 member safe
  exact (model V).no_false hd clean ht

/-- The two independent proof targets imply the byte-only impossibility of accepting an approved-axioms export containing a theorem of `False`. -/
theorem byteCorollary_of_components (semantics : SemanticCore.{u,w}) (bytes : ByteComposition.{u}) :
    ByteCorollary.{u,w} := byteCorollary_of_main (mainTheorem_of_components semantics bytes)

/-- With an explicit set-theory model and the main semantic theorem, approved-axioms bytes containing a theorem of `False` have no accepting final state. -/
theorem approved_axioms_no_false (V : Type w) [ConLeche.SetTheory V] (main : MainTheorem.{u,w})
    {T : Type u} (R : alloc.io.read.Read T) input bytes threads size
    (approved : ApprovedAxiomsOnly bytes) (hasFalse : HasTheoremFalse bytes) :
    ¬ ∃ finalState, Accepts R input bytes threads size finalState :=
  byteCorollary_of_main main V R input bytes threads size approved hasFalse

/-- Source-record preservation must account for every actual installed axiom of an accepted export. -/
def InstalledAxiomCoverage : Prop :=
  ∀ {T : Type u} (R : alloc.io.read.Read T) input bytes threads size finalState,
    Accepts R input bytes threads size finalState → ApprovedAxiomsOnly bytes →
    ∀ id d, lookupDecl finalState.env id = ok (some d) → d.kind = .Axiom →
      ∃ n, CNameReads finalState.env d.name n ∧ ApprovedAxiom n

/-- The byte-composition target discharges installed-axiom coverage from its exact source and installation coverage clauses. -/
theorem installedAxiomCoverage_of_composition (composition : ByteComposition.{u}) : InstalledAxiomCoverage.{u} := by
  intro T R input bytes threads size finalState accepted approved id d lookup kind
  obtain ⟨history, checked, preserved⟩ := composition R input bytes threads size finalState accepted
  exact approved_installed_axioms approved preserved checked.1 lookup kind

end
end Kernel.Proof.Spec
