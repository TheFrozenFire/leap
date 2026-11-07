import Proof.Inductive.ComputationCheckingFrame
import Proof.Inductive.GenerateNestedInstallation

open Aeneas Aeneas.Std Result Kernel.Proof.Spec Proof.Fixpoint

namespace Kernel.Proof.Inductive

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Successful ordinary generation installs every returned recursor with its complete declaration data before computation-rule checking; that final check preserves the installation environment. -/
theorem generate_recursors_installed {before after inds ctors recnames decls recursive reflexive}
    (h : inductive.generate before inds ctors recnames = ok (.Ok (decls, recursive, reflexive), after)) :
    ∀ declaration ∈ decls.val, lookupDecl after.env declaration.name = ok (some declaration) := by
  unfold inductive.generate at h
  iterate 10
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  obtain ⟨⟨typeResult, checker, params⟩, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at h
  try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
  cases typeResult with
  | Err error => simp at h
  | Ok level =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨formerResult, withFormers⟩, _, h⟩ := bind_eq_ok h
    try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    cases formerResult with
    | Err error => simp at h
    | Ok _ =>
      iterate 3
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
      obtain ⟨⟨ctorResult, checker'⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases ctorResult with
      | Err error => simp at h
      | Ok reflexive' =>
        obtain ⟨⟨declarationResult, withConstructors⟩, _, h⟩ := bind_eq_ok h
        try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
        cases declarationResult with
        | Err error => simp at h
        | Ok _ =>
          iterate 3
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          obtain ⟨⟨propResult, propChecker⟩, _, h⟩ := bind_eq_ok h
          obtain ⟨⟨checker'', k⟩, _, h⟩ := bind_eq_ok h
          try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
          cases propResult with
          | Err error => simp at h
          | Ok onlyProp =>
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            iterate 4
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
            obtain ⟨⟨generated, finalChecker⟩, _, h⟩ := bind_eq_ok h
            try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
            cases generated with
            | Err error => simp at h
            | Ok generated =>
              obtain ⟨⟨installedResult, installed⟩, installation, h⟩ := bind_eq_ok h
              try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
              cases installedResult with
              | Err error => simp at h
              | Ok _ =>
                obtain ⟨⟨checkedResult, checked⟩, checking, h⟩ := bind_eq_ok h
                try dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
                cases checkedResult with
                | Err error => simp at h
                | Ok _ =>
                  cases Result.ok_injective h
                  obtain ⟨environment, frame, trace⟩ := declare_spec installation
                  have finalEnv : after.env = environment :=
                    (congrArg parse.Input.env (check_computation_rules_frame checking)).trans
                      (congrArg parse.Input.env frame)
                  intro declaration member
                  rw [finalEnv]
                  exact trace.present declaration
                    (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using member)

/-- Successful generation with nested expansion installs every returned restored recursor, through either the ordinary path or the rollback and reinstallation path. -/
theorem generate_nested_recursors_installed {before after inds ctors recnames decls recursive reflexive}
    (h : inductive.generate_nested before inds ctors recnames = ok (.Ok (decls, recursive, reflexive), after)) :
    ∀ declaration ∈ decls.val, lookupDecl after.env declaration.name = ok (some declaration) := by
  rcases generate_nested_installation h with ⟨expanded, ordinary⟩ | nested
  · exact generate_recursors_installed ordinary
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, trace⟩ := nested
    intro declaration member
    exact trace.present declaration (List.mem_append_right _ member)

end Kernel.Proof.Inductive
