import Proof.Spec.DependencySyntax
import Proof.Spec.ExecutionSupport

open Aeneas Aeneas.Std Result ConLeche

namespace Kernel.Proof.ModelConstruction
open Nbe

universe v
variable {V : Type v}

/-- A declaration already installed in a prefix is installed in the full history. -/
theorem installed_of_take {history : Spec.DeclHistory} {i n}
    (prior : Spec.Installed (history.take i) n) : Spec.Installed history n := by
  obtain ⟨declaration, member, named⟩ := prior
  obtain ⟨entry, entryMember, member⟩ := List.mem_flatMap.mp member
  exact ⟨declaration, List.mem_flatMap.mpr
    ⟨entry, List.mem_of_mem_take entryMember, member⟩, named⟩

/-- Original declaration support supplies installed dependencies for every
ordinary checker input, independently of the scheduling boundary of its job. -/
theorem ordinary_input_dependencies {history : Spec.DeclHistory} {finalState} {idx : Nat}
    {entry : Spec.HistoryEntry} {declaration : Spec.SourceDecl} {n}
    (installed : Spec.HistoryInstalled history finalState)
    (atEntry : history[idx]? = some entry) (input : entry.source.event = .constant declaration)
    (safe : declaration.Safe)
    (use : Spec.ExprUses declaration.type n ∨
      (∃ body, declaration.value = some body ∧ Spec.ExprUses body n) ∨
      Spec.SourceKindUses declaration.kind n) :
    Spec.Installed history n ∧ Spec.DependsOn history declaration.name n := by
  obtain ⟨prior, path⟩ := ordinary_prefix_dependencies installed atEntry input safe use
  exact ⟨installed_of_take prior, path⟩

/-- A closed declaration reading is unchanged by the checking frame's local
syntax assignment. Every `Free` case is excluded by the closed reading. -/
theorem closed_reading_at_locals {terms environment handle expression}
    (reading : Spec.ExprReads terms environment Spec.noLocals handle expression)
    (locals : U32 → Option Expr) : Spec.ExprReads terms environment locals handle expression := by
  induction reading with
  | bound indexed => exact .bound indexed
  | free _ absent => cases absent
  | sort indexed level => exact .sort indexed level
  | const indexed named levels => exact .const indexed named levels
  | app indexed _ _ fn arg => exact .app indexed fn arg
  | lam indexed _ _ domain body => exact .lam indexed domain body
  | pi indexed _ _ domain body => exact .pi indexed domain body
  | letE indexed _ _ _ type value body => exact .letE indexed type value body
  | proj indexed named _ arg => exact .proj indexed named arg
  | nat indexed literal => exact .nat indexed literal
  | str indexed => exact .str indexed

/-- The type and original body handed to an ordinary checker have exactly
the dependency support required by scoped evaluator contracts. This uses
arena/source association and accepted history order, without a byte interface. -/
theorem ordinary_job_dependency_support {history : Spec.DeclHistory} {finalState} {idx : Nat}
    {entry : Spec.HistoryEntry} {declaration : Spec.SourceDecl} {job}
    {R : Reading V} (installed : Spec.HistoryInstalled history finalState)
    (atEntry : history[idx]? = some entry) (input : entry.source.event = .constant declaration)
    (jobReading : Spec.JobReads R.t R.env job declaration) :
    Supported R (fun n => Spec.Installed history n ∧ Spec.DependsOn history declaration.name n)
      (.term job.decl.ty) ∧
    ∀ handle, job.value = some handle →
      Supported R (fun n => Spec.Installed history n ∧ Spec.DependsOn history declaration.name n)
        (.term handle) := by
  obtain ⟨type, typeRead, typeSame⟩ := jobReading.2.2.1
  refine ⟨supported_term_of_reading (closed_reading_at_locals typeRead R.locals) ?_, ?_⟩
  · intro n use
    exact ordinary_input_dependencies installed atEntry input jobReading.2.2.2.2.2.2.2.2.2.2
      (.inl ((syntaxAgrees_uses typeSame n).mpr use))
  · intro handle value
    have bodyReading := jobReading.2.2.2.1
    rw [value] at bodyReading
    cases original : declaration.value with
    | none => simp only [original] at bodyReading
    | some body =>
      simp only [original] at bodyReading
      obtain ⟨actual, bodyRead, bodySame⟩ := bodyReading
      refine supported_term_of_reading (closed_reading_at_locals bodyRead R.locals) ?_
      intro n use
      exact ordinary_input_dependencies installed atEntry input jobReading.2.2.2.2.2.2.2.2.2.2
        (.inr (.inl ⟨body, original, (syntaxAgrees_uses bodySame n).mpr use⟩))

end Kernel.Proof.ModelConstruction
