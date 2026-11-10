import Proof.Reader.TermReachability
import Proof.Reader.DeclarationCapture
import Proof.Inductive.CheckerDefaultInitialization

open Aeneas Aeneas.Std Result Kernel.Proof.Spec

namespace Kernel.Proof.Reader
open Nbe

/-- Installer world establishment for the actual checker created from a reader snapshot. Source storage well-formedness and parameter readings are supplied separately by the reader. -/
def CheckerWorldReady (names : verified_arena.Arena env.NameKey)
    (terms : term.Terms) (environment : env.Environment) (store : nbe.Store)
    (params : alloc.vec.Vec U32) : Prop :=
  ∃ world : World, world.SyntaxStored ∧
    ∀ checker, check.Checker.new terms environment store params = ok checker →
      StructuralWorldMatches world names checker.en

/-- A reachable reader snapshot and its captured job establish every source-side premise of default checker initialization. -/
theorem job_defaultCheckerReady {before : parse.Input} {names store job source assignment}
    (coherent : NamesCoherent before.env)
    (reachable : Terms.StoreReachable before.env assignment before.t)
    (reading : JobReads before.t before.env job source)
    (default : nbe.Store.Insts.CoreDefaultDefault.default = ok store)
    (world : CheckerWorldReady names before.t before.env store job.decl.params) :
    Inductive.DefaultCheckerReady names before.t before.env store job.decl.params := by
  obtain ⟨wellformed, bound⟩ := reachable_checker_storage coherent reachable
  obtain ⟨W, stored, matching⟩ := world
  exact ⟨default, W, source.params, assignment, stored, wellformed, bound, reading.2.1, matching⟩

/-- Default-store checker initialization composes the reader's source invariant with the installer's world establishment. -/
theorem job_default_initialization {before : parse.Input} {names store job source assignment checker}
    (coherent : NamesCoherent before.env)
    (reachable : Terms.StoreReachable before.env assignment before.t)
    (reading : JobReads before.t before.env job source)
    (default : nbe.Store.Insts.CoreDefaultDefault.default = ok store)
    (world : CheckerWorldReady names before.t before.env store job.decl.params)
    (created : check.Checker.new before.t before.env store job.decl.params = ok checker) :
    ∃ W G frame, Inv W G frame names checker.en :=
  Inductive.checker_default_initialization names _ _ _ _ _
    (job_defaultCheckerReady coherent reachable reading default world) created

end Kernel.Proof.Reader
