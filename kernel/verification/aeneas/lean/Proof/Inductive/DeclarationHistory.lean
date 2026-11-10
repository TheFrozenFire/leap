import Proof.Inductive.PackageAssembly
import Proof.Inductive.HistoryBridge

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Inductive
open Nbe

/-- One ordered batch of declarations installed from kernel arenas, with their complete mathematical records. -/
structure ArenaDeclarationBatch where
  declarations : List env.Decl
  records : List InstalledDecl

/-- Declaration history independent of any serialization or input reader. -/
abbrev ArenaDeclarationHistory := List ArenaDeclarationBatch

def ArenaDeclarationHistory.declarations (history : ArenaDeclarationHistory) : List env.Decl :=
  history.flatMap ArenaDeclarationBatch.declarations

def ArenaDeclarationHistory.records (history : ArenaDeclarationHistory) : List InstalledDecl :=
  history.flatMap ArenaDeclarationBatch.records

/-- Every history record retains its original stored declaration, including body and package metadata. Every installed binding is represented, and every represented declaration is installed. -/
structure ArenaHistorySnapshot (history : ArenaDeclarationHistory) (terms : term.Terms)
    (environment : env.Environment) : Prop where
  readings : List.Forall₂ (DeclarationMatches terms environment) history.declarations history.records
  present : ∀ raw ∈ history.declarations, lookupDecl environment raw.name = ok (some raw)
  coverage : ∀ handle raw, lookupDecl environment handle = ok (some raw) →
    raw ∈ history.declarations ∧ raw.name = handle

/-- Retained declaration maps and arena growth preserve complete history readings and coverage. -/
theorem ArenaHistorySnapshot.mono {history terms terms' environment environment'}
    (snapshot : ArenaHistorySnapshot history terms environment)
    (growth : ReadingExtends terms terms' environment environment')
    (same : ∀ handle, lookupDecl environment' handle = lookupDecl environment handle) :
    ArenaHistorySnapshot history terms' environment' := by
  refine ⟨snapshot.readings.imp (fun _ _ reading => declarationMatches_mono reading growth), ?_, ?_⟩
  · intro raw member
    rw [same]
    exact snapshot.present raw member
  · intro handle raw present
    exact snapshot.coverage handle raw ((same handle).symm.trans present)

/-- Fresh installation appends exactly one batch, retaining all earlier records in order. -/
theorem ArenaHistorySnapshot.append {history batch terms terms' environment environment'}
    (snapshot : ArenaHistorySnapshot history terms environment)
    (effect : DeclarationAdditions environment environment' batch.declarations)
    (growth : ReadingExtends terms terms' environment environment')
    (readings : List.Forall₂ (DeclarationMatches terms' environment') batch.declarations batch.records) :
    ArenaHistorySnapshot (history ++ [batch]) terms' environment' := by
  have decls : (history ++ [batch]).declarations = history.declarations ++ batch.declarations := by
    simp [ArenaDeclarationHistory.declarations]
  have records : (history ++ [batch]).records = history.records ++ batch.records := by
    simp [ArenaDeclarationHistory.records]
  refine ⟨?_, ?_, ?_⟩
  · rw [decls, records]
    have append {xs ys} (earlier : List.Forall₂ (DeclarationMatches terms' environment') xs ys) :
        List.Forall₂ (DeclarationMatches terms' environment') (xs ++ batch.declarations) (ys ++ batch.records) := by
      induction earlier with
      | nil => exact readings
      | cons reading tail ih => exact .cons reading ih
    exact append (snapshot.readings.imp (fun _ _ reading => declarationMatches_mono reading growth))
  · intro raw member
    rw [decls] at member
    rcases List.mem_append.mp member with old | added
    · exact effect.retains _ _ (snapshot.present raw old)
    · exact effect.present raw added
  · intro handle raw present
    rw [decls]
    rcases effect.coverage handle raw present with old | ⟨added, key⟩
    · obtain ⟨member, key⟩ := snapshot.coverage handle raw old
      exact ⟨List.mem_append_left _ member, key⟩
    · exact ⟨List.mem_append_right _ added, key⟩

/-- One installation's actual declaration-map effects, arena extension and complete stored readings. -/
structure ArenaInstallation (before after : nbe.Engine) (batch : ArenaDeclarationBatch) : Prop where
  effect : DeclarationAdditions before.env after.env batch.declarations
  growth : ReadingExtends before.t after.t before.env after.env
  readings : List.Forall₂ (DeclarationMatches after.t after.env) batch.declarations batch.records

/-- Ordered installations, independent of when their queued checking jobs run. -/
inductive ArenaInstallations : nbe.Engine → ArenaDeclarationHistory → nbe.Engine → Prop
  | nil {engine} : ArenaInstallations engine [] engine
  | cons {before middle after batch rest} : ArenaInstallation before middle batch →
      ArenaInstallations middle rest after → ArenaInstallations before (batch :: rest) after

/-- The exact final fresh declaration effect is the concatenation of the batches in installation order. -/
theorem ArenaInstallations.effect {before after batches} (run : ArenaInstallations before batches after) :
    DeclarationAdditions before.env after.env batches.declarations := by
  induction run with
  | nil =>
    refine ⟨fun _ _ present => present, ?_, fun _ _ present => .inl present, ?_, ?_, ?_⟩ <;>
      simp [ArenaDeclarationHistory.declarations]
  | cons step tail ih => exact step.effect.append ih

/-- All source arenas and structural names survive the complete installation sequence. -/
theorem ArenaInstallations.growth {before after batches} (run : ArenaInstallations before batches after) :
    ReadingExtends before.t after.t before.env after.env := by
  induction run with
  | nil => exact ⟨.refl _, .refl _, .refl _⟩
  | cons step tail ih =>
    exact ⟨fun _ _ present => ih.nodes _ _ (step.growth.nodes _ _ present),
      fun _ _ present => ih.levels _ _ (step.growth.levels _ _ present),
      fun _ _ present => ih.names _ _ (step.growth.names _ _ present)⟩

/-- Installation captures every batch in order with exact final installed coverage, without requiring a queued declaration to have been checked at insertion time. -/
theorem ArenaInstallations.historySnapshot {before after batches history}
    (run : ArenaInstallations before batches after)
    (snapshot : ArenaHistorySnapshot history before.t before.env) :
    ArenaHistorySnapshot (history ++ batches) after.t after.env := by
  induction run generalizing history with
  | nil => simpa using snapshot
  | @cons before middle after batch rest step tail ih =>
    have next := snapshot.append step.effect step.growth step.readings
    simpa only [List.append_assoc, List.singleton_append] using ih next

/-- Final checking certificates assemble a complete checked declaration history. Installer initialization and its final invariant/world extension are explicit handoffs; certificates are required only at the final checking world. -/
theorem ArenaInstallations.checkedHistory {names before after source target batches history ghost frame}
    (run : ArenaInstallations before batches after)
    (initialMatching : WorldMatches source names before)
    (snapshot : ArenaHistorySnapshot history before.t before.env)
    (finalInvariant : Inv target ghost frame names after)
    (worldExtension : WorldExtends source target)
    (installedCertificates : ∀ raw ∈ batches.declarations, InstalledDeclarationCertificates target raw) :
    ArenaHistorySnapshot (history ++ batches) after.t after.env ∧ WorldMatches target names after := by
  have effect : DeclarationAdditions source.environment target.environment batches.declarations := by
    rw [← initialMatching.environment, ← finalInvariant.world.environment]
    exact run.effect
  have growth : ReadingExtends source.terms target.terms source.environment target.environment := by
    rw [← initialMatching.storage, ← finalInvariant.world.storage,
      ← initialMatching.environment, ← finalInvariant.world.environment]
    exact run.growth
  exact ⟨run.historySnapshot snapshot,
    effect.worldMatches initialMatching finalInvariant growth worldExtension installedCertificates⟩

end Kernel.Proof.Inductive
