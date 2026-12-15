import Layered.Check.DeclareFrames
import Layered.Check.InductiveEndToEnd

/-!
# Per-call Entry Point for Inductive Declarations

Decomposes `declaration.Input.declare` on a fresh inductive block into checking, finishing the package,
and registering the installed rows.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes termCell)
open Metalean.Checker.Value (GenericProjOK HeadSpec quotHeadSpec KQuotKind)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

/-- Splitting `declaration.Input.declare` on a fresh inductive block into `inductive.add_typed`,
`parse.Input.finish_package` and, inside a module, the registration of the installed names,
exporting the outer frame and checking-store invariants. -/
theorem inductive_declare_entry_ok
    {inp inp' : parse.Input} {block : declaration.InductiveBlock}
    (hFresh : declaration.identical.Input.identical_redeclaration inp (.Inductive block) = Result.ok (.Ok false))
    (h : declaration.Input.declare inp (.Inductive block) = Result.ok (.Ok (), inp')) :
    ∃ inp1 inp2 : parse.Input,
      inductive.add_typed inp block = Result.ok (.Ok (), inp1) ∧
      parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), inp2) ∧
      DeclRegistered (.Inductive block) inp2 inp' ∧
      inp2.t = inp1.t ∧
      inp2.env = inp1.env ∧
      InputOuterEq inp2 inp ∧
      inp2.transaction_failed = false ∧
      inp2.context = inp1.context ∧
      inp2.generations = inp1.generations ∧
      inp2.package_verdicts.2 = inp1.package_verdicts.2 ∧
      inp2.package_verdicts.1 = inp1.package_verdicts.1 ∧
      (HolderOK inp1.t inp1.env inp1.package_verdicts.1 inp1.package_verdicts.2 →
        HolderOK inp2.t inp2.env inp2.package_verdicts.1 inp2.package_verdicts.2) := by
  obtain ⟨checked, htf, hdi, hcases⟩ := declare_ok_cases h
  rcases hcases with ⟨hid, -, -⟩ | ⟨hid, harm, hreg⟩
  · rw [hFresh] at hid
    cases Result.ok_injective hid
  · obtain ⟨inp1, hadd, hfp⟩ :
        ∃ inp1, inductive.add_typed inp block = Result.ok (.Ok (), inp1) ∧
          parse.Input.finish_package inp1 (.Ok ()) = Result.ok (.Ok (), checked) := harm
    obtain ⟨-, -, -, -, hcnt⟩ := finish_package_ok hfp
    have hO := inductive_add_typed_outer_eq hadd
    rw [hcnt] at hfp hreg
    exact ⟨inp1, { inp1 with count := checked.count }, hadd, hfp, hreg, rfl, rfl, hO,
      hO.vtf.2.2.trans htf, rfl, rfl, rfl, rfl, fun hh => hh⟩

#print axioms inductive_declare_entry_ok

end Layered.Check
