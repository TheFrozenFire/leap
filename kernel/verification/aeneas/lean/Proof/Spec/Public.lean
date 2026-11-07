module

public import Proof.Spec.History

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Kernel.Proof.Spec

noncomputable section

universe u w

open ConLeche.SetTheory ConLeche.SetModel

/-- Con-leche's `Model` shape with membership asserted exactly for clean constants. The proof point and graph representation are those of `SetTheory`/`SetModel`, not an externally chosen marker. -/
def RelevantModel (V : Type w) [ConLeche.SetTheory V] (env : ConLeche.Env)
    (clean : ConLeche.Name → Prop) : Prop :=
  ∃ cval : ConLeche.Name → (ConLeche.LevelParam → Nat) → V,
    (∀ c ∈ env.consts, clean c.name → ∀ (φ : ConLeche.LevelParam → Nat) (ρ : ConLeche.BVarIdx → V),
      ∃ T, ConLeche.Denotes cval env φ ρ c.toConstantVal.type T ∧ cval c.name φ ∈ˢ T) ∧
    (∀ (φ : ConLeche.LevelParam → Nat) (ρ : ConLeche.BVarIdx → V) (F : V),
      ConLeche.Denotes cval env φ ρ (.const ConLeche.falseName []) F → F = empty) ∧
    (∀ (u : ConLeche.Level) (φ : ConLeche.LevelParam → Nat) (ρ : ConLeche.BVarIdx → V) (E A a b : V),
      ConLeche.Denotes cval env φ ρ (.const ConLeche.eqName [u]) E →
      A ∈ˢ univ (ConLeche.Level.eval φ u) → a ∈ˢ A → b ∈ˢ A →
      app (app (app E A) a) b = eqv a b)

/-- The restricted model is consistent on the empty semantic export, even if every name is marked clean. This does not assert that the executable accepts a zero-byte input (it requires metadata). -/
theorem relevantModel_empty (V : Type w) [ConLeche.SetTheory V] (clean : ConLeche.Name → Prop) :
    RelevantModel V ConLeche.Env.empty clean := by
  refine ⟨fun _ _ => empty, ?_, ?_, ?_⟩
  · simp [ConLeche.Env.empty]
  · intro φ ρ F h
    cases h with
    | const hf _ => simp [ConLeche.Env.find?, ConLeche.Env.empty] at hf
  · intro u φ ρ E A a b h
    cases h with
    | const hf _ => simp [ConLeche.Env.find?, ConLeche.Env.empty] at hf

/-- A nonempty semantic environment can require membership for every stored constant: its single inductive denotes the empty proposition and its type denotes the universe of propositions. -/
theorem relevantModel_singleton_false (V : Type w) [ConLeche.SetTheory V] :
    RelevantModel V ⟨[.indInfo ⟨ConLeche.falseName, [], .sort .zero⟩ { all := [ConLeche.falseName] }], []⟩ (fun _ => True) := by
  refine ⟨fun _ _ => empty, ?_, ?_, ?_⟩
  · intro c hc _ φ ρ
    simp only [List.mem_singleton] at hc
    subst c
    exact ⟨_, .sort, empty_mem_univ 0⟩
  · intro φ ρ F h
    cases h
    rfl
  · intro u φ ρ E A a b h
    cases h with
    | const hf _ =>
      simp [ConLeche.Env.find?, ConLeche.ConstantInfo.name, ConLeche.ConstantInfo.toConstantVal,
        ConLeche.eqName, ConLeche.falseName] at hf

/-- Membership for a clean constant whose type is `False` contradicts the fixed meaning of `False`. -/
theorem RelevantModel.no_false {V : Type w} [ConLeche.SetTheory V] {env clean}
    (h : RelevantModel V env clean) {c} (hc : c ∈ env.consts) (hclean : clean c.name)
    (ht : c.toConstantVal.type = .const ConLeche.falseName []) : False := by
  obtain ⟨cval, hmem, hfalse, _⟩ := h
  obtain ⟨T, hT, hm⟩ := hmem c hc hclean (fun _ => 0) (fun _ => empty)
  rw [ht] at hT
  rw [hfalse _ _ _ hT] at hm
  exact not_mem_empty _ hm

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

/-- Semantic target: an exact accepted declaration/checking history has a syntax image independent of the chosen set theory, and that image has a relevant model in every such theory. -/
def SemanticCore : Prop :=
  ∀ history finalState, AcceptedHistory.{u} history finalState →
    ∃ env, EnvironmentReads finalState.t finalState.env env ∧
      ∀ (V : Type w) [ConLeche.SetTheory V], RelevantModel V env (Clean history)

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
  obtain ⟨env, reading, model⟩ := semantics history finalState checked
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

/-- A complete accepted history turns approved byte axioms into cleanliness of every installed declaration. -/
theorem clean_of_approved_bytes {bytes history finalState}
    (approved : ApprovedAxiomsOnly bytes) (preserved : SourcePreserved bytes history)
    (installed : HistoryInstalled history finalState) {n} (hn : Installed history n) : Clean history n := by
  apply clean_of_axiom_free hn
  rintro m ⟨d, hd, rfl, hk, hbad⟩
  exact hbad (approved_history_axioms approved preserved installed d hd hk)

/-- Exact source and installed coverage preserve a theorem's declared `False` type in every denotation image. -/
theorem false_record_survives {bytes history finalState env}
    (hasFalse : HasTheoremFalse bytes) (preserved : SourcePreserved bytes history)
    (installed : HistoryInstalled history finalState) (reading : EnvironmentReads finalState.t finalState.env env) :
    ∃ d ∈ env.consts, Installed history d.name ∧ d.toConstantVal.type = .const ConLeche.falseName [] := by
  obtain ⟨located, hl, source, hs, _, ht⟩ := hasFalse.2 _ preserved.1
  obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hl
  obtain ⟨decl, hd, _hn, _, hty, _⟩ := installed.sources entry he source hs
  have hmem : decl ∈ history.installed := List.mem_flatMap.mpr ⟨entry, he, hd⟩
  obtain ⟨id, raw, hlookup, _, hmatch⟩ := installed.reading decl hmem
  have imageMem := (reading.mem_iff decl.image).mpr ⟨id, raw, hlookup, hmatch.1⟩
  refine ⟨decl.image, imageMem, ⟨decl, hmem, hmatch.2.2.1.symm⟩, ?_⟩
  have agree := hmatch.2.2.2.2.1
  rw [hty, ht] at agree
  exact agree.const_nil

/-- The main theorem proves the standalone byte headline without assuming the existence of a set-theory model. The caller supplies that hypothesis. -/
theorem byteCorollary_of_main (main : MainTheorem.{u,w}) : ByteCorollary.{u,w} := by
  intro V theory T R input bytes threads size approved hasFalse accepted
  obtain ⟨finalState, accepted⟩ := accepted
  obtain ⟨history, env, checked, preserved, reading, model⟩ := main R input bytes threads size finalState accepted
  obtain ⟨d, hd, hn, ht⟩ := false_record_survives hasFalse preserved checked.1 reading
  exact (model V).no_false hd (clean_of_approved_bytes approved preserved checked.1 hn) ht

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
